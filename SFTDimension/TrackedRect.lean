import SFTDimension.TrackedWeighted
import SFTDimension.Endpoints
import SFTDimension.Model

namespace SFTDimension.TrackedRect
open Dim Rectangle TrackedRecut TrackedDelay TrackedWeighted
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

theorem after_bound {M : Counts 4} {n : Nat} (hb : bounded M n) (e : Edge 4) :
    bounded (after M e) (n+e.extra+1) := by
  intro j hj
  unfold after change
  rw [hb _ (by omega),if_neg (show e≠j from fun eq => by rw [←eq] at hj; omega)]
  unfold produce
  split
  · rw [hb ⟨e.dst,j.dst,j.extra-e.extra-1⟩ (by change n < j.extra-e.extra-1; omega)]
    omega
  · omega

def twice (M : Counts 4) (x y : Edge 4) := after (after M x) y

theorem twice_eq {M : Counts 4} {x y : Edge 4} (h : x.src≠y.dst) :
    ∀ j, twice M x y j = M j + change M x j + change M y j := by
  intro j
  have eq : produce (after M x) y j = produce M y j := by
    unfold produce; split
    · simp [after,untouched M x ⟨y.dst,j.dst,j.extra-y.extra-1⟩ h]
    · rfl
  change M j + change M x j + change (after M x) y j = _
  congr 1; unfold change; rw [eq]

theorem next_has {M : Counts 4} {x y : Edge 4} (h : x.src≠y.src) (q : 0<M y) :
    0<after M x y := by simpa [after,untouched _ _ _ h] using q

structure Pair (M : Counts 4) (x y : Edge 4) : Prop where
  xloop : x.src≠x.dst
  yloop : y.src≠y.dst
  cross : x.src≠y.dst
  revcross : y.src≠x.dst
  distinct : x.src≠y.src
  xhas : 0<M x
  yhas : 0<M y

def pairGood {M x y} (h : Good M) (p : Pair M x y) : Good (twice M x y) :=
  after_good (after_good h p.xhas) (next_has p.distinct p.yhas)

theorem bounded_mono {M n m} (h : bounded M n) (le : n≤m) : bounded M m :=
  fun j hj => h j (by omega)

theorem row_pair {L n M x y} (hM : Good M) (hb : bounded M n) (p : Pair M x y)
    (hx : x.extra≤n) (hy : y.extra≤n) (hL : 3*n+2≤L) :
    BasePath (countdown (L:=L) M hM) (countdown (twice M x y) (pairGood hM p)) := by
  have h₁ := after_bound hb x
  have h₂ := after_bound h₁ y
  exact (row_step hM (bounded_mono hb (by omega)) x (by omega) p.xloop p.xhas
    (bounded_mono h₁ (by omega))).trans
    (row_step (after_good hM p.xhas) (bounded_mono h₁ (by omega)) y (by omega) p.yloop
      (next_has p.distinct p.yhas) (bounded_mono h₂ (by omega)))

def cls {L} (A : Mat (Size L) (Size L)) (k : Nat) (i : Fin 4) :=
  stage A k (unitVec (base L i))

theorem col_pair {L n M x y} (hM : Good M) (hb : bounded M n) (p : Pair M x y)
    (hx : x.extra≤n) (hy : y.extra≤n) (hL : 3*n+2≤L) :
    ∃ F : Iso (countdown (L:=L) (opp M) (opp_good hM))
        (countdown (L:=L) (opp (twice M x y)) (opp_good (pairGood hM p))),
      Path _ _ F.act ∧ ∀ i : Fin 4,
      F.act (cls _ 0 i) = cls _ 0 i +
        (if i=x.dst then cls _ (x.extra+1) x.src else 0) +
        (if i=y.dst then cls _ (y.extra+1) y.src else 0) := by
  have h₁ := after_bound hb x
  have h₂ := after_bound h₁ y
  obtain ⟨F,f,ff⟩ := col_step (L:=L) hM (bounded_mono hb (by omega)) x (by omega) p.xloop p.xhas
    (bounded_mono h₁ (by omega))
  obtain ⟨G,g,gg⟩ := col_step (L:=L) (after_good hM p.xhas) (bounded_mono h₁ (by omega)) y
    (by omega) p.yloop (next_has p.distinct p.yhas) (bounded_mono h₂ (by omega))
  refine ⟨F.thenIso G,f.append g,fun i => ?_⟩
  change G.act (F.act (cls _ 0 i)) = _
  have f₁ (i) : F.act (cls _ 0 i) =
      cls _ 0 i + (if i=x.dst then cls _ (x.extra+1) x.src else 0) := ff i
  have g₁ (i) : G.act (cls _ 0 i) =
      cls _ 0 i + (if i=y.dst then cls _ (y.extra+1) y.src else 0) := gg i
  rw [f₁,G.forward.add,g₁]
  by_cases q : i=x.dst
  · simp only [q,if_true]
    unfold cls
    rw [morph_stage G.forward,show G.act (stage _ 0 (unitVec (base L x.src))) = cls _ 0 x.src from
        by simpa [p.cross,add_zero] using g₁ x.src]
    unfold cls
    rw [late_stage,Nat.zero_add]
    rw [add_assoc,add_comm (if x.dst=y.dst then _ else _) _,←add_assoc]
    rfl
  · simp [q,G.forward.zero,add_zero]
    try rfl

/-- A common rectangle when each signed part has two distinct sources.
The chosen two steps on each side commute on their operand rows. -/
theorem common {M T : Counts 4} {x y z w : Edge 4}
    (rect : Rect [x,y,z,w])
    (alg : ∀ j, T j = M j + change M x j + change M y j -
      change M z j - change M w j) :
    twice M x y = twice T z w := by
  have hxy := rect x (by simp) y (by simp)
  have hzw := rect z (by simp) w (by simp)
  have unchanged (a : Edge 4) (ha : a ∈ [z,w]) (k : Edge 4) :
      change T a k = change M a k := by
    unfold change produce
    split
    · congr 1
      rw [alg]
      have r (b : Edge 4) (hb : b ∈ [x,y,z,w]) :
          change M b ⟨a.dst,k.dst,k.extra-a.extra-1⟩=0 :=
        untouched _ _ _ (rect b hb a (by simp at ha ⊢; exact Or.inr (Or.inr ha)))
      rw [r x (by simp),r y (by simp),r z (by simp),r w (by simp)]
      omega
    · rfl
  funext k
  rw [twice_eq hxy,twice_eq hzw,unchanged z (by simp),unchanged w (by simp),alg]
  omega

end SFTDimension.TrackedRect

namespace SFTDimension.TrackedRect
open Dim Rectangle TrackedRecut TrackedDelay TrackedWeighted
set_option linter.unusedSimpArgs false

def padGood (A : Mat 4 4) : Good (pad A 4) := by
  intro e; unfold pad; split <;> omega
theorem padBound (A : Mat 4 4) : bounded (pad A 4) 0 := by
  intro e h; simp [pad,show e.extra≠0 by omega]
theorem pad_entry (A : Mat 4 4) (i j : Fin 4) (k : Nat) :
    pad A 4 ⟨i,j,k⟩ = if k=0 then en A i j else 0 := by
  by_cases h : k=0 <;> simp [pad,h,i.isLt,j.isLt,Bipartite.mult_cast,en]

def embed (L : Nat) : Mat 4 (Size L) where
  act x y := if lev y=0 then x (vert y) else 0
  add _ _ _ := by dsimp; split <;> rfl
  pos x hx y := by dsimp; split; exact hx _; omega

def project (L : Nat) : Mat (Size L) 4 where
  act x i := x (base L i)
  add _ _ _ := rfl
  pos _ h i := h (base L i)

theorem embed_row (L : Nat) (i : Fin 4) :
    embed L (unitVec i)=unitVec (base L i) := by
  funext y
  change (if lev y=0 then unitVec i (vert y) else 0) = _
  have eq : base L i=y ↔ lev y=0 ∧ i=vert y := by
    constructor
    · intro h; rw [←h]; simp
    · rintro ⟨e,g⟩; apply state_ext; simp [e,g]; simpa using g
  by_cases h : lev y=0 <;> simp [unitVec,eq,h]

theorem project_row (L : Nat) (x : State L) :
    project L (unitVec x) = if lev x=0 then unitVec (vert x) else fun _=>0 := by
  funext j
  change unitVec x (base L j) = _
  have eq : x=base L j ↔ lev x=0 ∧ vert x=j := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨e,g⟩; apply state_ext; simp [e,g]; simpa using g
  by_cases h : lev x=0 <;> simp [unitVec,eq,h]

theorem pad_trim {L} (A : Mat 4 4) (c : Nat) (hc : c≤L) :
    BasePath (hybrid (L:=L) (pad A 4) (padGood A) (fun _=>0) c)
      (hybrid (pad A 4) (padGood A) (fun _=>0) 0) := by
  induction c with
  | zero => exact BasePath.refl _
  | succ c ih =>
    have h := (trim_gen (a:=fun _=>0) (padGood A) (c+1) (by omega) hc
      (fun i j => by rw [pad_entry]; simp)).1
    exact h.trans (ih (by omega))

theorem base_embed (L : Nat) (A : Mat 4 4) :
    ∃ F : Iso A (countdown (L:=L) (pad A 4) (padGood A)),
      Path _ _ F.act ∧ ∀ i : Fin 4,
        F.act (stage A 0 (unitVec i))=cls _ 0 i := by
  let R := embed L
  let S := (project L).thenM A
  let B := hybrid (L:=L) (pad A 4) (padGood A) (fun _=>0) 0
  have rs : R.thenM S=A := by
    apply Mat.ext; funext x
    change A (project L (embed L x)) = A x
    congr 1; funext j
    change (if lev (base L j)=0 then x (vert (base L j)) else 0) = _
    simp
  have sr : S.thenM R=B := by
    apply mat_ext; intro x y
    change embed L (A (project L (unitVec x))) y = en B x y
    rw [project_row]
    change (if lev y=0 then A (if lev x=0 then unitVec (vert x) else fun _=>0) (vert y) else 0) = _
    simp only [B,en_hybrid]
    rcases state_cases x with rfl | ⟨i,k,hk,hp,rfl⟩ | ⟨i,k,hk,rfl⟩
    · simp [show 2*L+1≠0 by omega]
    · rw [down_row hk hp]
      simp [show k≠0 by omega,show ¬ k≤0 by omega]
    · by_cases ys : y=spare L
      · simp [ys,show 2*L+1≠0 by omega]
      · rw [up_row hk _ ys]
        simp only [lev_up,vert_up]
        by_cases k₀ : k=0
        · subst k; simp [pad_entry,en]
          by_cases y₀ : lev y=0 <;> simp [y₀]
        · simp [k₀,show L+k≠0 by omega,show 0<k by omega]
  let h := elementary_of_factors R S rs sr
  obtain ⟨G,pg,gg⟩ := (pad_trim A L (Nat.le_refl L)).symm
  let F := SE.iso (k:=0) (l:=1) h
  refine ⟨F.thenIso G,(Path.edge h).append pg,fun i => ?_⟩
  change G.act (F.act (stage A 0 _)) = _
  rw [show F.act (stage A 0 (unitVec i))=stage B 0 (R (unitVec i)) from map_rep _ h.forward 0 0 _,
    show R (unitVec i)=unitVec (base L i) from embed_row L i,gg]
  rfl
end SFTDimension.TrackedRect
