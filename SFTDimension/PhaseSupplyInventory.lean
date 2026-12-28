import SFTDimension.PhaseSupplyPair

/-! Transfer geometric hub-avoidance supply to the named principal
periodic system after any hub-preserving actual extraction, at arbitrary
rank and with the original time step. -/
namespace SFTDimension.PhaseSupply
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open PeriodicAction
variable {d e : Nat} {M : Mat e e} {A : Counts d} {o : Fin d}
  {p : Fin e} {D : Fin d → Nat} {h k : Nat}

def unitNames (M : Mat e e) :
    RankTiling.Iso (Rectangle.unit M (Nat.le_refl e)) (lab (ShortCycleTable.unit M)) :=
  .ofSame (TilingIso.rename ShortCycleTable.asLetter ShortCycleTable.asArrow
    ShortCycleTable.arrow_letter ShortCycleTable.letter_arrow (fun _ => rfl))

theorem unitKeeps (M : Mat e e) (p : Fin e) :
    RankTiling.Keeps p p (unitNames M) := by
  intro X hx t
  constructor
  · rintro ⟨z,hz,eq⟩
    exact ⟨ShortCycleTable.asArrow z,hz,eq⟩
  · rintro ⟨z,hz,eq⟩
    exact ⟨ShortCycleTable.asLetter z,by
      change X t (ShortCycleTable.asArrow (ShortCycleTable.asLetter z))
      rwa [ShortCycleTable.arrow_letter],eq⟩

namespace Inventory

variable (f : RankTiling.Iso (Rectangle.unit M (Nat.le_refl e)) (lab A))
    (g : Normal A o D h)

def code (x : Point M) : Words A := f.act (graph x)

theorem code_inj : Function.Injective (code f) := by
  intro x y he
  apply graph_inj
  simpa only [code,f.left (tiled x _),f.left (tiled y _)] using congrArg f.inv he

theorem code_surj {X : Words A} (v : Tiled (lab A) X) : ∃ x : Point M, code f x=X := by
  refine ⟨read (f.back v),?_⟩
  rw [code,read_spec,f.right v]

theorem code_shift (x : Point M) (t : Int) :
    code f (x.shift t)=shift (code f x) t := by
  have eq : graph (x.shift t)=shift (graph x) t := by
    funext j y
    simp [graph,Point.shift,shift,Int.add_comm t j]
  rw [code,eq,shift_code f.forward]
  rfl

theorem code_avoids (keep : RankTiling.Keeps p o f) (x : Point M) (a : AvoidsHub p x) :
    Avoids o (code f x) := by
  intro i hit
  obtain ⟨z,hz,hp⟩ := (keep _ (tiled x _) i).mp hit
  exact a i (hz.symm ▸ hp)

theorem period {x : Point M} {y : Letter A} {t : Int}
    (a : code f x=orbit y t) (l : y.edge.len=k) : Least x k := by
  obtain ⟨r,h⟩ := orbit_least y t
  rw [l] at r h
  refine ⟨by have := y.edge.pos; omega,code_inj f ?_,?_⟩
  · rw [code_shift,a,r]
  · intro j hj jk eq
    apply h j (by omega) (by omega)
    rw [←a,←code_shift,eq]

def name (k : Nat) (i : Fin (Basis.count D k)) : Letter A :=
  g.base (Basis.label D k i) (by rw [Basis.duration i]; exact Basis.positive i)

theorem name_len (i : Fin (Basis.count D k)) : (name g k i).edge.len=k :=
  (g.base_len _ _).trans (congrArg Int.ofNat (Basis.duration i))

def Occurs (i : Fin (Basis.count D k)) (j : Fin (OrbitCount.count M k)) : Prop :=
  ∃ t,code f (OrbitCount.representative M k j)=orbit (name g k i) t

theorem exists_name (i : Fin (Basis.count D k)) : ∃ j,Occurs f g i j := by
  obtain ⟨x,hx⟩ := code_surj f (orbit_tiled (x:=name g k i) rfl 0)
  obtain ⟨j,⟨t,h⟩,_⟩ := OrbitCount.exact_count (period f hx (name_len g i))
  refine ⟨j,-t,?_⟩
  have ex : x.shift (-t)=OrbitCount.representative M k j := by
    rw [←h,OrbitCount.shift_add,show t + -t=0 by omega,OrbitCount.shift_zero]
  rw [←ex,code_shift,hx,Supply.orbit_shift_add,Int.zero_add]

theorem same_name {i j : Fin (Basis.count D k)} {z : Fin (OrbitCount.count M k)}
    (a : Occurs f g i z) (b : Occurs f g j z) : i=j := by
  obtain ⟨s,a⟩:=a
  obtain ⟨t,b⟩:=b
  have w : orbit (name g k i) s (-s) (name g k i) := by
    simp [orbit,show -s+s=0 by omega]
  rw [←a,b] at w
  have e : Basis.label D k i=Basis.label D k j :=
    congrArg (fun x : Letter A => x.edge.src) w.1
  have h := congrArg (fun v => (Basis.vertices D k).idxOf v) e
  have z1 := congrArg Fin.val (Basis.rank_label i (Basis.duration i) (Basis.positive i))
  have z2 := congrArg Fin.val (Basis.rank_label j (Basis.duration j) (Basis.positive j))
  exact Fin.ext (z1.symm.trans (h.trans z2))

theorem same_rep {i : Fin (Basis.count D k)} {y z : Fin (OrbitCount.count M k)}
    (a : Occurs f g i y) (b : Occurs f g i z) : y=z := by
  obtain ⟨s,a⟩:=a
  obtain ⟨t,b⟩:=b
  apply OrbitCount.disjoint
  refine ⟨t-s,code_inj f ?_⟩
  rw [code_shift,a,b,Supply.orbit_shift_add,show s+(t-s)=t by omega]

theorem covers_point (l : k≤h) {x : Point M} (h : Least x k)
    (no : Avoids o (code f x)) : ∃ i : Fin (Basis.count D k),∃ t,code f x=orbit (name g k i) t := by
  have v : Tiled (lab A) (code f x) := f.good (tiled x _)
  have w : shift (code f x) k=code f x := by rw [←code_shift,h.2.1]
  obtain ⟨z,hz,t,b⟩ := g.classify v no h.1 l w
  have e : D z=k := Supply.period_unique (period f b (g.base_len _ hz)) h
  let i := Basis.rank D k z e h.1
  have q : Basis.label D k i=z := Basis.label_rank z e h.1
  have r : name g k i=g.base z hz := by
    apply Letter.ext
    · change arc (Basis.label D k i) (Basis.label D k i) (D (Basis.label D k i))=_
      rw [q]
      rfl
    · rfl
  exact ⟨i,t,by rw [r]; exact b⟩

theorem distinct_names {x y : Point M} (hne : ¬ OrbitCount.Same x y)
    {i j : Fin (Basis.count D k)} {s t : Int}
    (hx : code f x=orbit (name g k i) s) (hy : code f y=orbit (name g k j) t) : i≠j := by
  rintro rfl
  apply hne
  refine ⟨t-s,code_inj f ?_⟩
  rw [code_shift,hx,hy,Supply.orbit_shift_add,show s+(t-s)=t by omega]

private theorem fit {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have aux : ∀ L : List (Fin b), (∀ i, f i ∈ L) → a ≤ L.length := by
    induction a with
    | zero => intro L _; omega
    | succ a ih =>
      intro L mem
      let z : Fin (a+1) := ⟨a,by omega⟩
      let q := fun i : Fin a => f i.castSucc
      have inj : Function.Injective q := fun _ _ e => Fin.castSucc_inj.mp (h e)
      have good (i : Fin a) : q i ∈ L.erase (f z) := by
        have ne : f i.castSucc ≠ f z := fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val (h e))
        exact (List.mem_erase_of_ne ne).mpr (mem _)
      have k := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at k
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i => List.mem_finRange _)

include f g in
theorem fits (k : Nat) : Basis.count D k≤OrbitCount.count M k := by
  apply fit (fun i => (exists_name f g (k:=k) i).choose)
  intro i j e
  dsimp only at e
  exact same_name f g (e ▸ (exists_name f g i).choose_spec) (exists_name f g j).choose_spec

include f g in
theorem equal_of_avoids (l : k≤h)
    (a : ∀ x : Point M,Least x k→Avoids o (code f x)) :
    OrbitCount.count M k=Basis.count D k := by
  have all (j : Fin (OrbitCount.count M k)) : ∃ i,Occurs f g i j :=
    covers_point f g l (OrbitCount.least j) (a _ (OrbitCount.least j))
  apply Nat.le_antisymm _ (fits f g k)
  apply fit (fun j => (all j).choose)
  intro y z e
  dsimp only at e
  exact same_rep f g (e ▸ (all y).choose_spec) (all z).choose_spec

include g in
theorem supply (keep : RankTiling.Keeps p o f) (rich : HubOrbitSupply M p) :
    Signed.Supply (OrbitCount.count M) (Basis.count D) h where
  fits k _ _ := fits f g k
  pair := by
    intro k kp kh
    rcases rich k kp with all|⟨x,y,hx,hy,ne,ax,ay⟩
    · exact .inl (equal_of_avoids f g kh (fun x h=>code_avoids f keep x (all x h)))
    · right
      obtain ⟨i,s,hi⟩ := covers_point f g kh hx (code_avoids f keep x ax)
      obtain ⟨j,t,hj⟩ := covers_point f g kh hy (code_avoids f keep y ay)
      have ni := distinct_names f g ne hi hj
      apply Nat.le_of_not_gt
      intro ht
      apply ni
      apply Fin.ext
      have b := i.isLt
      have c := j.isLt
      omega

end Inventory

open PreparedActualExistence CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {M₁ : Mat m m} {M₂ : Mat n n}

/-- All signed periodic corrections have the necessary supply on every
actual extraction skeleton of our phase-rich common preparation.
No assumption on the unknown comparison data is needed. -/
theorem skeleton_supply (P : RichPair M₁ M₂) (T : Skeleton P.P K) (hn : T.h≤T.n) :
    Signed.Supply (OrbitCount.count M₁) (Basis.count T.Q.durations) T.h := by
  have g : Normal T.Q.Y.table (T.Q.Y.hub T.o) T.Q.durations T.h :=
    RichExtract.normal T.Q.left_mark hn T.Q.left_clear
  obtain ⟨f,he⟩ : ∃ f : RankTiling.Iso (lab (ShortCycleTable.unit P.P.C.matrix)) (lab T.Q.Y.table),
      RankTiling.Keeps P.P.C.hub (T.Q.Y.hub T.o) f := by
    rw [←UnitChart.unit_table_eq]
    exact ⟨T.leftFrom,T.leftKeep⟩
  let p' := (unitNames P.P.C.matrix).comp f
  have keeps : RankTiling.Keeps P.P.C.hub (T.Q.Y.hub T.o) p' :=
    RankTiling.Keeps.comp (unitKeeps _ _) he
  have S := Inventory.supply p' g keeps P.rich
  have counts : OrbitCount.count M₁=OrbitCount.count P.P.C.matrix :=
    funext (PeriodicAction.count_eq P.P.forwardA)
  exact counts ▸ S

#print axioms skeleton_supply
end SFTDimension.PhaseSupply
