import SFTDimension.RetimingCoordinates
import SFTDimension.RetimingRelativeSG
import SFTDimension.Relative
import SFTDimension.SGAction

/-! Extend an action on a shift-invariant subset of periodic points,
with its supplied coordinate embedding, by fixing the complement.
In every degree the SG cost agrees with that of the restricted action.
No canonical agreement of the two systems' orbit representatives is
required. -/
namespace SFTDimension.Periodic
open Rectangle.Retiming
noncomputable section

variable {m a n : Nat}

theorem perm_ext_act {α : Type} {p q : Perm α}
    (h : ∀ x,p.act x=q.act x) : p=q := by
  have act := funext h
  have undo : p.undo=q.undo := by
    funext x
    calc
      p.undo x = p.undo (p.act (q.undo x)) := by rw [act,q.right]
      _ = q.undo x := p.left _
  cases p; cases q; simp only at act undo; subst_vars; rfl

theorem embed_advance (f : Points m n→Points a n)
    (comm : ∀ x,f (step x)=step (f x)) (x : Points m n) (k : Nat) :
    f (x.1,advance x.2 k)=((f x).1,advance (f x).2 k) := by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [←advance_add,←advance_add]
    change f (step (x.1,advance x.2 k))=_
    rw [comm,ih]; rfl

theorem embed_formula (f : Points m n→Points a n)
    (comm : ∀ x,f (step x)=step (f x)) (hn : 0<n) (x : Points m n) :
    f x=((f (atZero hn x.1)).1,advance x.2 (f (atZero hn x.1)).2.val) := by
  have e : advance (atZero hn x.1).2 x.2.val=x.2 := by
    apply Fin.ext; simp [atZero,advance,Nat.mod_eq_of_lt x.2.isLt]
  have z := embed_advance f comm (atZero hn x.1) x.2.val
  rw [e] at z
  exact z.trans (Prod.ext rfl (Fin.ext (by simp [advance,Nat.add_comm])))

theorem embed_label_inj (f : Points m n→Points a n) (inj : Function.Injective f)
    (comm : ∀ x,f (step x)=step (f x)) (hn : 0<n) :
    Function.Injective (fun i=>(f (atZero hn i)).1) := by
  intro i j h
  let t := (f (atZero hn i)).2
  let u := (f (atZero hn j)).2
  let k := n-t.val+u.val
  have e : advance t (n-t.val)=⟨0,hn⟩ := by
    apply Fin.ext; unfold advance
    change (t.val+(n-t.val))%n=0
    rw [Nat.add_sub_of_le (Nat.le_of_lt t.isLt),Nat.mod_self]
  have eq : advance t k=u := by
    unfold k
    rw [←advance_add,e]
    apply Fin.ext; simp [advance,Nat.mod_eq_of_lt u.isLt]
  have z := embed_advance f comm (atZero hn i) k
  change f (i,advance (atZero hn i).2 k)=((f (atZero hn i)).1,advance t k) at z
  change (f (atZero hn i)).1=(f (atZero hn j)).1 at h
  rw [eq,h] at z
  exact congrArg Prod.fst (inj (z.trans (Prod.ext rfl rfl)))

private theorem fit {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α)
    (inj : Function.Injective f) (xs : List α) (mem : ∀ i, f i ∈ xs) :
    m ≤ xs.length := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    let j : Fin (m+1) := ⟨m,by omega⟩
    let g : Fin m → α := fun i => f i.castSucc
    have gi : Function.Injective g := by
      intro i k eq
      exact Fin.castSucc_inj.mp (inj eq)
    have gm (i : Fin m) : g i ∈ xs.erase (f j) := by
      have ne : f i.castSucc ≠ f j := fun eq =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val (inj eq))
      exact (List.mem_erase_of_ne ne).mpr (mem _)
    have z := ih g gi _ gm
    rw [List.length_erase_of_mem (mem j)] at z
    have := List.length_pos_of_mem (mem j)
    omega

theorem embed_size (f : Points m n→Points a n) (inj : Function.Injective f)
    (comm : ∀ x,f (step x)=step (f x)) (hn : 0<n) : m≤a := by
  simpa using fit (fun i=>(f (atZero hn i)).1) (embed_label_inj f inj comm hn)
    (List.finRange a) (fun _=>List.mem_finRange _)

/-- Move the embedded cycles into consecutive initial coordinates,
respecting their independently prescribed phase origins. -/
theorem coordinate_permutation {b : Nat} (f : Points m n→Points (m+b) n)
    (inj : Function.Injective f) (comm : ∀ x,f (step x)=step (f x)) :
    ∃ q : Perm (Points (m+b) n),Commutes q ∧
      ∀ x,q.act (Fin.castAdd b x.1,x.2)=f x := by
  by_cases hn : 0<n
  · obtain ⟨σ,spec⟩ := Supply.extend (show m≤m+b by omega)
      (fun i=>(f (atZero hn i)).1) (embed_label_inj f inj comm hn)
    let turn (i : Fin (m+b)) := if hi : i.val<m then (f (atZero hn ⟨i.val,hi⟩)).2.val else 0
    refine ⟨assemble σ turn n,assemble_commutes _ _ _,?_⟩
    intro x
    rw [embed_formula f comm hn x]
    apply Prod.ext
    · exact spec x.1
    · change advance x.2 (turn (Fin.castAdd b x.1))=_
      simp [turn,x.1.isLt]
  · have z : n=0 := by omega
    subst n
    exact ⟨⟨id,id,fun _=>rfl,fun _=>rfl⟩,fun _=>rfl,fun x=>Fin.elim0 x.2⟩

variable {M B : Nat→Nat}
abbrev Inclusion (M A : Nat→Nat) := ∀ n,Points (M n) n→Points (A n) n

theorem pad_conjugate_on (f : Points m n→Points (m+a) n)
    (q : Perm (Points (m+a) n)) (sq : ∀ x,q.act (Fin.castAdd a x.1,x.2)=f x)
    (p : Perm (Points m n)) (x : Points m n) :
    (composePerm (composePerm (reverse q) (padOrbits a p)) q).act (f x)=f (p.act x) := by
  rw [←sq x]
  change q.act (padAct a p.act (q.undo (q.act _)))=_
  rw [q.left,padAct_on,sq]

theorem pad_conjugate_outside (f : Points m n→Points (m+a) n)
    (q : Perm (Points (m+a) n)) (sq : ∀ x,q.act (Fin.castAdd a x.1,x.2)=f x)
    (p : Perm (Points m n)) (y : Points (m+a) n) (out : ∀ x,f x≠y) :
    (composePerm (composePerm (reverse q) (padOrbits a p)) q).act y=y := by
  have le : m≤(q.undo y).1.val := by
    by_cases h : (q.undo y).1.val<m
    · let x : Points m n := (⟨(q.undo y).1.val,h⟩,(q.undo y).2)
      have e : (Fin.castAdd a x.1,x.2)=q.undo y := Prod.ext (Fin.ext rfl) rfl
      have z := sq x
      rw [e,q.right] at z
      exact False.elim (out x z.symm)
    · omega
  change q.act (padAct a p.act (q.undo y))=y
  rw [padAct_outside _ _ _ le,q.right]

/-- Compatibility at a finite cutoff suffices: lower-period signs
are transported together with the phase origins. -/
theorem extension_sg_padded
    (f : Inclusion M (fun j=>M j+B j))
    (inj : ∀ j,Function.Injective (f j))
    (comm : ∀ j x,f j (step x)=step (f j x))
    (p : System M) (hp : ∀ j,Commutes (p j))
    (u : System (fun j=>M j+B j)) {n : Nat} (hn : 0<n)
    (inside : ∀ j,0<j→j≤n→∀ x,(u j).act (f j x)=f j ((p j).act x))
    (outside : ∀ j,0<j→j≤n→∀ y,(∀ x,f j x≠y)→(u j).act y=y) :
    sg u n=sg p n := by
  let q : System (fun j=>M j+B j) := fun j=>
    Classical.choose (coordinate_permutation (f j) (inj j) (comm j))
  have hq : ∀ j,Commutes (q j) := fun j=>
    (Classical.choose_spec (coordinate_permutation (f j) (inj j) (comm j))).1
  have sq : ∀ j x,(q j).act (Fin.castAdd (B j) x.1,x.2)=f j x := fun j=>
    (Classical.choose_spec (coordinate_permutation (f j) (inj j) (comm j))).2
  let v : System (fun j=>M j+B j) := fun j=>
    composePerm (composePerm (reverse (q j)) (padOrbits (B j) (p j))) (q j)
  have he : sg u n=sg v n := by
    apply Relative.sg_congr hn
    intro j hj hN
    apply perm_ext_act
    intro y
    by_cases yes : ∃ x,f j x=y
    · obtain ⟨x,rfl⟩:=yes
      rw [inside j hj hN]
      exact (pad_conjugate_on (f j) (q j) (sq j) (p j) x).symm
    · exact (outside j hj hN y (fun x z=>yes ⟨x,z⟩)).trans
        (pad_conjugate_outside (f j) (q j) (sq j) (p j) y (fun x z=>yes ⟨x,z⟩)).symm
  rw [he]
  have e : sg v n=sg (fun j=>padOrbits (B j) (p j)) n := by
    unfold v
    exact sg_conjugate _ _ (fun j=>padOrbits_commutes (B j) (p j) (hp j))
      (fun j=>reverse_commutes (q j) (hq j)) n hn
  rw [e,padOrbits_sg]

/-- The unused labels need not be explicitly counted or enumerated.
Only equality at n=0 is technically supplied (the degree with no
phase coordinates at all). -/
theorem extension_sg {A : Nat→Nat}
    (f : Inclusion M A) (inj : ∀ j,Function.Injective (f j))
    (comm : ∀ j x,f j (step x)=step (f j x))
    (zero : M 0≤A 0)
    (p : System M) (hp : ∀ j,Commutes (p j)) (u : System A) {n : Nat} (hn : 0<n)
    (inside : ∀ j,0<j→j≤n→∀ x,(u j).act (f j x)=f j ((p j).act x))
    (outside : ∀ j,0<j→j≤n→∀ y,(∀ x,f j x≠y)→(u j).act y=y) :
    sg u n=sg p n := by
  let B j := A j-M j
  have le (j : Nat) : M j≤A j := by
    by_cases h : 0<j
    · exact embed_size (f j) (inj j) (comm j) h
    · have eq : j=0 := by omega
      rw [eq]; exact zero
  have e : (fun j=>M j+B j)=A := funext fun j=>by unfold B; have := le j; omega
  let k := fun j=>PeriodicAction.reindex (n:=j) (congrFun e j).symm
  let g : Inclusion M (fun j=>M j+B j) := fun j x=>k j (f j x)
  let v : System (fun j=>M j+B j) := PeriodicAction.pullSystem e u
  have kv : ∀ j y,k j ((u j).act y)=(v j).act (k j y) := by
    intro j y
    rw [PeriodicAction.pullSystem_act]
    unfold k
    rw [PeriodicAction.reindex_back]
  have ki : ∀ j,Function.Injective (k j) := by
    intro j x y h
    unfold k at h
    simpa only [PeriodicAction.reindex_back] using congrArg (PeriodicAction.reindex (congrFun e j)) h
  have z := extension_sg_padded g
    (fun j x y h=>inj j (ki j h)) (fun j x=>by unfold g k; rw [comm]; rfl)
    p hp v hn (by
      intro j hj hN x; unfold g; rw [←kv,inside j hj hN]) (by
      intro j hj hN y out
      let z := PeriodicAction.reindex (congrFun e j) y
      have eq : k j z=y := PeriodicAction.reindex_back _ _
      rw [←eq,←kv,outside j hj hN z (fun x h=>out x (by unfold g; rw [h,eq]))])
  simpa only [v,PeriodicAction.pullSystem_sg] using z

#print axioms extension_sg
end
end SFTDimension.Periodic
