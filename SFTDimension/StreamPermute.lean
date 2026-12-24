import SFTDimension.StreamEquiv

/-!
Changing the three positions used in the cut. Arbitrary permutations
preserve both the word relation and delay, including odd permutations
which need not themselves be elementary. The construction below also
gives the conjugating automorphism on the concrete board.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol
variable {d n k : Nat} {U V P : Auto (Board d)}

def permWord (f : Idx d → Idx d) : Word d → Word d
  | .one => 1
  | .e i j p s => .e (f i) (f j) p s
  | .mul u v => permWord f u * permWord f v

theorem perm_act (f : Idx d → Idx d) (hf : Function.Injective f)
    (u : Word d) (z : Poly.V (Idx d)) (i : Idx d) :
    (permWord f u).act z (f i) = u.act (z ∘ f) i := by
  induction u generalizing z i with
  | one => rfl
  | e ii jj p s =>
    funext j
    have e : f i = f ii ↔ i = ii := ⟨@hf i ii,congrArg f⟩
    have t : f ii = f jj ↔ ii = jj := ⟨@hf ii jj,congrArg f⟩
    simp only [permWord,Poly.W.act,e,t,ne_eq,Function.comp_apply]
  | mul u v a b =>
    rw [permWord,Poly.act_mul,a]
    have eq : ((permWord f v).act z) ∘ f = v.act (z ∘ f) := funext (b z)
    rw [eq]; rfl

theorem perm_rel (f : Idx d → Idx d) (hf : Function.Injective f)
    (sf : Function.Surjective f) {u v : Word d} (e : Poly.Rel n false u v) :
    Poly.Rel n false (permWord f u) (permWord f v) := by
  induction e with
  | exactEq eq =>
    apply Poly.Rel.exactEq
    intro z; funext i
    obtain ⟨i,rfl⟩ := sf i
    rw [perm_act f hf,perm_act f hf,eq]
  | high i j p h => exact .high (f i) (f j) p h
  | swap _ _ _ _ _ e _ => cases e
  | sym _ i => exact i.sym
  | join _ _ i j => exact i.join j
  | mul _ _ i j => exact .mul i j

def Permutes (P : Auto (Board d)) (f : Idx d → Idx d) : Prop :=
  ∀ z i, code (P.f z) (f i) = code z i

theorem perm_run (f : Idx d → Idx d) (hf : Function.Injective f)
    (sf : Function.Surjective f) (p : Permutes P f) (u : Word d) :
    run (permWord f u) = P.comp ((run u).comp P.inv) := by
  apply auto_ext
  intro z
  apply inj
  funext i
  obtain ⟨i,rfl⟩ := sf i
  change code ((run (permWord f u)).f z) (f i) =
    code (P.f ((run u).f (P.g z))) (f i)
  rw [run_code,p,run_code,perm_act f hf]
  have e : code z ∘ f = code (P.g z) := by
    funext j
    exact (congrArg (fun w => code w (f j)) (P.right z)).symm.trans (p _ j)
  rw [e]

theorem EqualAt.permute (h : EqualAt n U V) (P : Auto (Board d))
    (f : Idx d → Idx d) (hf : Function.Injective f) (sf : Function.Surjective f)
    (p : Permutes P f) :
    EqualAt n (P.comp (U.comp P.inv)) (P.comp (V.comp P.inv)) := by
  obtain ⟨u,v,rfl,rfl,e⟩ := h
  exact ⟨_,_,perm_run f hf sf p u,perm_run f hf sf p v,perm_rel f hf sf e⟩

private theorem finiteBound {d : Nat} (u : Fin d → T) (l : List (Fin d)) :
    ∃ k, ∀ n ≥ k, ∀ i ∈ l, (u i).atN (n+1) 0 = 0 := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨k,e⟩ := ih
    obtain ⟨r,p⟩ := (u i).law
    refine ⟨k+r,?_⟩
    intro n hn j hj
    rcases List.mem_cons.mp hj with h|h
    · subst j
      exact congrFun (p n (by omega)) 0
    exact e n (by omega) j h

def bundle (u : Fin d → T) : M d where
  atN n i := (u i).atN n 0
  law := by
    obtain ⟨k,e⟩ := finiteBound u (List.finRange d)
    exact ⟨k,fun n h => funext fun i => e n h i (by simp)⟩

def reorder (g : Idx d → Idx d) (z : Board d) : Board d :=
  (bundle (fun i => proj (g (.old i)) z), proj (g .a) z, proj (g .b) z)

theorem code_reorder (g : Idx d → Idx d) (z : Board d) (i : Idx d) :
    code (reorder g z) i = code z (g i) := by
  cases i <;> rfl

def reorderHom (g : Idx d → Idx d) : Hom (Board d) (Board d) where
  fn := reorder g
  add x y := by
    apply inj
    funext i n
    rw [code_add,code_reorder,code_reorder,code_reorder,code_add]
  time z := by
    apply inj
    funext i n
    rw [code_reorder]
    have t (x : Board d) (j : Idx d) :
        code ((Board d).t x) j n = if n=0 then 0 else code x j (n-1) := by
      unfold code
      rw [Hom.time]
      cases n <;> rfl
    rw [t,t,code_reorder]

def permutation (f g : Idx d → Idx d) (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i) :
    Auto (Board d) where
  f := reorderHom g
  g := reorderHom f
  left z := by
    apply inj; funext i
    change code (reorder f (reorder g z)) i = _
    rw [code_reorder,code_reorder,gf]
  right z := by
    apply inj; funext i
    change code (reorder g (reorder f z)) i = _
    rw [code_reorder,code_reorder,fg]

theorem permutation_spec (f g : Idx d → Idx d) (fg : ∀ i, f (g i) = i)
    (gf : ∀ i, g (f i) = i) : Permutes (permutation f g fg gf) f := by
  intro z i
  change code (reorder g z) (f i) = _
  rw [code_reorder,gf]

theorem EqualAt.reindex (h : EqualAt n U V) (f g : Idx d → Idx d)
    (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i) :
    let P := permutation f g fg gf
    EqualAt n (P.comp (U.comp P.inv)) (P.comp (V.comp P.inv)) := by
  have hf : Function.Injective f := by
    intro i j e
    simpa only [gf] using congrArg g e
  exact h.permute _ f hf (fun i => ⟨g i,fg i⟩) (permutation_spec f g fg gf)

end SFTDimension.Stream

namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol
variable {d n k : Nat} {U V P : Auto (Board d)} {f g : Idx d → Idx d}

theorem Permutes.proj_eq (p : Permutes P f) (z : Board d) (i : Idx d) :
    proj (f i) (P.f z) = proj i z := by
  apply PresentationModel.ext
  intro m; funext j
  rw [show j=0 by omega]
  exact congrFun (p z i) m

theorem Permutes.inverse (p : Permutes P f) (fg : ∀ i, f (g i) = i) :
    Permutes P.inv g := by
  intro z i
  have t := p (P.g z) (g i)
  rw [P.right,fg] at t
  exact t.symm

theorem Permutes.conj_iff (p : Permutes P f) (fg : ∀ i, f (g i) = i)
    (gf : ∀ i, g (f i) = i) :
    EqualAt n (P.comp (U.comp P.inv)) (P.comp (V.comp P.inv)) ↔ EqualAt n U V := by
  have e {t u : Idx d → Idx d} (h : ∀ i, u (t i) = i) : Function.Injective t := by
    intro i j m
    simpa only [h] using congrArg u m
  have undo (A : Auto (Board d)) :
      P.inv.comp ((P.comp (A.comp P.inv)).comp P.inv.inv) = A := by
    apply auto_ext
    intro z
    change P.g (P.f (A.f (P.g (P.f z)))) = A.f z
    rw [P.left,P.left]
  refine ⟨fun h => ?_,fun h => h.permute P f (e gf) (fun i => ⟨_,fg i⟩) p⟩
  have r := h.permute P.inv g (e fg) (fun i => ⟨_,gf i⟩) (p.inverse fg)
  rwa [undo,undo] at r

def swapIdx (i j k : Idx d) : Idx d :=
  if k=i then j else if k=j then i else k

theorem swapIdx_twice (i j k : Idx d) : swapIdx i j (swapIdx i j k) = k := by
  simp only [swapIdx]; grind

def swapAuto (i j : Idx d) :=
  permutation (swapIdx i j) (swapIdx i j) (swapIdx_twice i j) (swapIdx_twice i j)

theorem swap_spec (i j : Idx d) : Permutes (swapAuto i j) (swapIdx i j) :=
  permutation_spec _ _ _ _

theorem swap_mark (i : Fin d) (z : Board d) :
    proj .a ((swapAuto .a (.old i)).f z) = proj (.old i) z := by
  have r := (swap_spec .a (.old i)).proj_eq z (.old i)
  simpa [swapIdx] using r

theorem EqualAt.swap (h : EqualAt n U V) (i j : Idx d) :
    let P := swapAuto i j
    EqualAt n (P.comp (U.comp P.inv)) (P.comp (V.comp P.inv)) :=
  h.reindex _ _ (swapIdx_twice i j) (swapIdx_twice i j)

theorem EqualAt.permute_delayed (h : EqualAt n U V)
    (pu : Delayed k U.f) (pv : Delayed k V.f)
    (p : Permutes P f) (fg : ∀ i, f (g i) = i) (gf : ∀ i, g (f i) = i) :
    EqualAt n (P.comp (U.comp P.inv)) (P.comp (V.comp P.inv)) ∧
    Delayed k (P.comp (U.comp P.inv)).f ∧ Delayed k (P.comp (V.comp P.inv)).f :=
  ⟨(p.conj_iff fg gf).mpr h,delayed_conj _ _ pu,delayed_conj _ _ pv⟩

end SFTDimension.Stream
