import SFTDimension.RectPhysicalLift
import SFTDimension.SupplyTolerance
import SFTDimension.AnalyticJointError

/-!
Direct conversion from the rational weighted-mass envelope to the actual
finite supplier allowance. This eliminates the need for any subsequent
postulated stream-action or per-coefficient growth bound.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def supplyWeight (J : Layout d) : Rat := (J.F.v:Rat)/(J.F.u:Rat)

theorem supplyWeight_pos (J : Layout d) : 0<supplyWeight J := by
  have p := Rat.natCast_pos.mpr J.F.pos
  have q := Rat.natCast_pos.mpr (Nat.lt_trans J.F.pos J.F.rate)
  exact Rat.mul_pos p (Rat.inv_pos.mpr q)

theorem supplyWeight_lt (J : Layout d) : supplyWeight J < 1 := by
  have q := Rat.natCast_pos.mpr (Nat.lt_trans J.F.pos J.F.rate)
  apply (Rat.div_lt_iff q).mpr
  rw [Rat.one_mul]
  exact Rat.natCast_lt_natCast.mpr J.F.rate

theorem sub_coeff (A B : M Int d) (i : Edge d) :
  (A -ₘ B) i.src i.dst (i.extra+1) = read_presentation B i - read_presentation A i := by
  simp [sub,add,neg,read_presentation]; omega

theorem read_table (X : Counts d) : read_presentation (I -ₘ adjacency X)=X := by
  funext i
  rcases i with ⟨i,j,k⟩
  by_cases eq : i=j
  · subst j; simp [read_presentation,sub,add,neg,I,identity,adjacency,SeriesInverse.unit]
  · simp [read_presentation,sub,add,neg,I,identity,adjacency,eq]

theorem identity_zero (X : Counts d) : ∀ i j, (I -ₘ adjacency X) i j 0=I i j 0 := by
  intro i j
  simp [sub,add,neg,adjacency]

theorem MatrixRoute.early_sources {s : Fin d} {A B : M Int d} {l : List (M Int d)}
  (p : MatrixRoute s h A B l) : ∀ Z∈l, Early h A Z := by
  induction p with
  | nil => simp
  | cons m _ ih =>
    intro Z z
    rcases List.mem_cons.mp z with rfl|z
    · exact Early.refl _ _
    · exact m.early.trans (ih Z z)

theorem Early.symm {A B : M Int d} (e : Early h A B) : Early h B A :=
  fun i j n hn=>(e i j n hn).symm

theorem MatrixRoute.late_sources {s : Fin d} {A B : M Int d} {l : List (M Int d)}
  (p : MatrixRoute s h A B l) : ∀ Z∈l, Early h B Z :=
  fun Z hz=>p.early.symm.trans (p.early_sources Z hz)

theorem MatrixRoute.same_sources {s : Fin d} {A B : M Int d} {l : List (M Int d)}
  (p : MatrixRoute s h A B l) : ∀ Z∈l, SupplierRow s A Z := by
  induction p with
  | nil => simp
  | cons m _ ih =>
    intro Z z
    rcases List.mem_cons.mp z with rfl|z
    · rfl
    · exact m.same.trans (ih Z z)

theorem MatrixRoute.prepend {s : Fin d} {A B : M Int d} {l : List (M Int d)}
    (path : MatrixRoute s h A B l) (hh : 0<h)
    {J : Layout d} (hs : s=J.s) {R Q : Counts d}
    (id : ∀ i j, A i j 0=I i j 0)
    (close : ∀ Z∈l, J.Close R (read_presentation Z) ∨ J.Close Q (read_presentation Z))
    (tail : J.Compare R Q (read_presentation B)) : J.Compare R Q (read_presentation A) := by
  subst s
  induction path with
  | nil => exact tail
  | cons m _ ih =>
    exact .step (close _ List.mem_cons_self) (m.to_graph hh id)
      (ih (fun i j => (m.early i j 0 hh).symm.trans (id i j))
        (fun X h=>close X (List.mem_cons_of_mem _ h)) tail)

/-- The error bound at the supplier rate implies `Close` with precisely
one copy of the precomputed threshold, for every coefficient loss. -/
theorem close_of_norm (J : Layout d) {R : Counts d} {A : M Int d}
    (early : Early h (I -ₘ adjacency (J.table R)) A)
    (late : ∀ i : Edge d, J.bound 1 i < h)
    (size : NormBound (supplyWeight J) 1
      (castMatrix (K:=Rat) (A -ₘ (I -ₘ adjacency (J.table R))))) :
    J.Close R (read_presentation A) := by
  intro i loss
  let n := i.extra+1
  have hn : h≤n := by
    apply Nat.le_of_not_gt
    intro t
    have e := early i.src i.dst n t
    have e' := congrArg (fun x : Int=>-x) e
    change read_presentation (I -ₘ adjacency (J.table R)) i = read_presentation A i at e'
    rw [read_table] at e'
    omega
  refine ⟨1,by have := late i; omega,?_⟩
  have rp : 0≤supplyWeight J := Rat.le_of_lt (supplyWeight_pos J)
  have wt := AnalyticJointError.weighted_coefficient (r:=⟨supplyWeight J,rp⟩) size i.src i.dst n
  change magnitude (((A -ₘ (I -ₘ adjacency (J.table R))) i.src i.dst n : Int) : Rat)*
    (supplyWeight J)^n ≤ 1 at wt
  change magnitude (((A -ₘ (I -ₘ adjacency (J.table R))) i.src i.dst (i.extra+1) : Int) : Rat)*
    (supplyWeight J)^n ≤ 1 at wt
  rw [sub_coeff,read_table] at wt
  have m : (0:Rat) ≤ ((J.table R i - read_presentation A i : Int) : Rat) :=
    Rat.intCast_nonneg.mpr (by omega)
  rw [magnitude,if_pos m] at wt
  have up : (0:Rat)<(J.F.u:Rat) := Rat.natCast_pos.mpr (Nat.lt_trans J.F.pos J.F.rate)
  have uq := Rat.pow_pos up (n:=n)
  have wt' := Rat.mul_le_mul_of_nonneg_right wt (Rat.le_of_lt uq)
  have eq : supplyWeight J ^ n * (J.F.u : Rat)^n = (J.F.v : Rat)^n := by
    unfold supplyWeight
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,pow_succ]
      calc
        _ = (((J.F.v:Rat)/(J.F.u:Rat))^n*(J.F.u:Rat)^n) * (((J.F.v:Rat)/(J.F.u:Rat))*(J.F.u:Rat)) := by
          let a := ((J.F.v:Rat)/(J.F.u:Rat))^n
          let b := ((J.F.v:Rat)/(J.F.u:Rat))
          let c := (J.F.u:Rat)^n
          let d := (J.F.u:Rat)
          change (a*b)*(c*d)=(a*c)*(b*d)
          rw [Rat.mul_assoc a b,←Rat.mul_assoc b c d,Rat.mul_comm b c,Rat.mul_assoc c b d,←Rat.mul_assoc a c]
        _ = _ := by rw [ih,Rat.div_mul_cancel (Rat.ne_of_gt up)]
  rw [Rat.mul_assoc,eq,Rat.one_mul] at wt'
  have wz : (((J.table R i-read_presentation A i:Int):Rat)*((J.F.v:Rat)^n)) ≤ (J.F.u:Rat)^n := wt'
  rw [Rat.mul_comm] at wz
  simp only [Nat.one_mul]
  apply Rat.intCast_le_intCast.mp
  rw [Rat.intCast_mul]
  simpa only [Rat.intCast_natCast, Rat.natCast_pow] using wz

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- One chart works for both actual prepared tables provided the moved
rows agree. The retained old rows may differ arbitrarily. -/
theorem frame_table (J : Layout d) {R : Counts d}
    (proj : J.proj=L.project) (bridge : J.bridge=H.bridge)
    (reserve : J.Reserves R)
    (assigned : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (moved : L.D (adjacency R)=L.D V) :
    H.frame (I -ₘ L.coarse (adjacency R)) = I -ₘ adjacency (J.table R) := by
  have t := physical_table L J proj reserve assigned
  rw [show J.old R = Split.coarse L.project R by unfold Layout.old; rw [proj],←coarse_adjacency L reserve.good,
    bridge,moved] at t
  rw [t]
  have md : ∀ i j, L.old i=false ∨ L.old j=false → L.coarse (adjacency R) i j=fun _=>0 := by
    intro i j hh
    rcases hh with hh|hh
    · exact (old_inactive L (V:=adjacency R) hh).1 _
    · funext n; unfold CopyLayout.coarse
      apply sum_zero; intro k; rw [adjacency_assigned L assigned k j hh]; split <;> rfl
  unfold frame Pleft PrightInv KL TR
  simp only [mul_assocM]
  rw [←mul_assocM T.S (I -ₘ L.coarse (adjacency R)),T.central _ md,
    mul_assocM (I -ₘ L.coarse (adjacency R)),←mul_assocM T.S T.Sinv,T.inverse.1,left_id]

/-- The tolerances can be fixed from the chart and logical norm bounds,
strictly before the signed route, its length or its maximal degree is
known. The same choice works for every route at those bounds. -/
theorem choose_envelope (J : Layout d) {b c : Rat} (bp : 0≤b) (cp : 0≤c) (N : Nat) :
  ∃ h : Nat, N≤h ∧ 0<h ∧ (∀ i : Edge d, J.bound 1 i < h) ∧
    ∃ e : Rat, 0<e ∧ H.envelope (supplyWeight J) b c e h≤1 := by
  have p : 0≤b*b := Rat.mul_nonneg bp bp
  obtain ⟨e,ep,eb⟩ := rationalArch.small (1/2) (by grind : (0:Rat)<1/2) (b*b) p
  have t : 0≤b*c*b := Rat.mul_nonneg (Rat.mul_nonneg bp cp) bp
  have s : 0≤15*(b*c*b) := Rat.mul_nonneg (by decide) t
  obtain ⟨x,xp,xb⟩ := rationalArch.small (1/2) (by grind : (0:Rat)<1/2) (15*(b*c*b)) s
  let δ := if x≤1 then x else 1
  have δp : 0<δ := by unfold δ; split <;> grind
  have δ1 : δ≤1 := by unfold δ; split <;> grind
  have δx : δ≤x := by unfold δ; split <;> grind
  have rp := Rat.le_of_lt (supplyWeight_pos J)
  obtain ⟨h,hh,dh⟩ := choose_split (K:=Rat) rationalArch rp (supplyWeight_lt J)
    (show 0≤b+b by grind) δp (max N (SupplyTolerance.degrees J+1))
  have nh : N≤h := Nat.le_trans (Nat.le_max_left _ _) hh
  have dh' : SupplyTolerance.degrees J+1≤h := Nat.le_trans (Nat.le_max_right _ _) hh
  refine ⟨h,nh,by omega,fun i=>Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (SupplyTolerance.degrees_bound J i)) dh',e,ep,?_⟩
  have it : H.tolerance (supplyWeight J) b h≤δ := dh
  have itp : 0≤H.tolerance (supplyWeight J) b h := Rat.mul_nonneg (by grind) (Rat.pow_nonneg rp)
  have radb := rad_linear itp (Rat.le_trans it δ1) 4
  have k : ((2:Rat)^4-1)=15 := by grind
  rw [k] at radb
  have r1 := Rat.mul_le_mul_of_nonneg_right radb t
  have r2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans it δx) s
  have r3 : rad (H.tolerance (supplyWeight J) b h) 4*(b*c*b) ≤ 1/2 := by
    apply Rat.le_trans r1
    have eq1 : 15*H.tolerance (supplyWeight J) b h*(b*c*b)=
      (15*(b*c*b))*H.tolerance (supplyWeight J) b h := by
      rw [Rat.mul_assoc,Rat.mul_comm (H.tolerance (supplyWeight J) b h),←Rat.mul_assoc]
    rw [eq1]
    exact Rat.le_trans r2 xb
  unfold envelope
  have eq2 : b*e*b=(b*b)*e := by rw [Rat.mul_assoc,Rat.mul_comm e,←Rat.mul_assoc]
  rw [eq2]
  have z := OrderedAdd.add_le_add eb r3
  exact Rat.le_trans z (by grind)

/-- A fully concrete conditional positive completion. The target is
related by the very same chart as the source, not a second unrelated
basis change. The signed logical walk is the sole missing route input. -/
theorem completion {m n : Nat} {A0 : Mat m m} {B0 : Mat n n}
    {u : m≤d} {v' : n≤d} (J : Layout d) {R Q : Counts d}
    (proj : J.proj = L.project) (bridge : J.bridge=H.bridge)
    (src : Move (Rectangle.unit A0 u) (lab (J.old R)))
    (dst : Move (Rectangle.unit B0 v') (lab (J.old Q)))
    (a : J.Reserves R) (b : J.Reserves Q)
    (assignR : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (assignQ : ∀ i j n, L.old j=false → Q ⟨i,j,n⟩=0)
    (original : V=adjacency R)
    (moved : L.D (adjacency Q)=L.D V)
    (same : ∀ i : Edge d, i.src=J.s ∨ i.src=J.r → R i=Q i)
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p)=V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p)=V H.bridge.dst (H.marked q))
    (poly : Polynomial V)
    {c e D : Rat} (cp : 0≤c) (ep : 0≤e) (dp : 0≤D)
    (chart : H.ChartMass (supplyWeight J) D)
    (late : ∀ i : Edge d, J.bound 1 i < h) (hh : 0<h)
    (envelope : H.envelope (supplyWeight J) D c e h ≤ 1)
    {l : List (M Int d)}
    (route : H.LogicalRoute h (I -ₘ L.coarse V) (I -ₘ L.coarse (adjacency Q)) l)
    (size : ∀ Z∈l, NormBound (supplyWeight J) c (castMatrix (K:=Rat) Z))
    (close : ∀ Z∈l, NormBound (supplyWeight J) e (castMatrix (K:=Rat) (Z -ₘ (I -ₘ L.coarse V)))) :
    Topology.Conjugate A0 B0 := by
  have fst : H.frame (I -ₘ L.coarse V)=I -ₘ adjacency (J.table R) := by
    calc
      _ = H.frame (I -ₘ L.coarse (adjacency R)) := congrArg (fun X=>H.frame (I -ₘ L.coarse X)) original
      _ = _ := H.frame_table J proj bridge a assignR (congrArg (L.D (K:=Int)) original.symm)
  have lst := H.frame_table J proj bridge b assignQ moved
  have rp := Rat.le_of_lt (supplyWeight_pos J)
  obtain ⟨t,path,_,bd⟩ := H.lift_route route chart rp (Rat.le_of_lt (supplyWeight_lt J))
    dp cp ep poly (show SupplierRow H.bridge.src H.physical (H.frame (I -ₘ L.coarse V)) by rw [H.frame_start]; rfl)
    sameS sameR size close
  rw [fst,lst] at path
  have supplier : H.bridge.src=J.s := by rw [←bridge]; rfl
  have p := path.compare hh supplier (identity_zero (J.table R)) (read_table (J.table Q))
    (H:=J) (R:=R) (Q:=Q) (fun Z hz=>Or.inl (close_of_norm J (path.early_sources Z hz) late (by
      have x := bd Z hz; rw [fst] at x
      exact fun _ i=>Rat.le_trans (x _ i) envelope)))
  rw [read_table] at p
  exact J.conjugate src dst a b same p

/-- Two-segment version for the situation after the low-precision
initial walk. The prefix provides its own (possibly unrelated) delay
and local reserve estimates. The high-precision output walks around
the target rather than the source. -/
theorem completion_from {m n : Nat} {A0 : Mat m m} {B0 : Mat n n}
    {u : m≤d} {v' : n≤d} (J : Layout d) {R Q : Counts d}
    (proj : J.proj = L.project) (bridge : J.bridge=H.bridge)
    (src : Move (Rectangle.unit A0 u) (lab (J.old R)))
    (dst : Move (Rectangle.unit B0 v') (lab (J.old Q)))
    (a : J.Reserves R) (b : J.Reserves Q)
    (assignQ : ∀ i j n, L.old j=false → Q ⟨i,j,n⟩=0)
    (original : V=adjacency R)
    (moved : L.D (adjacency Q)=L.D V)
    (same : ∀ i : Edge d, i.src=J.s ∨ i.src=J.r → R i=Q i)
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p)=V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p)=V H.bridge.dst (H.marked q))
    (poly : Polynomial V)
    {c e D : Rat} (cp : 0≤c) (ep : 0≤e) (dp : 0≤D)
    (chart : H.ChartMass (supplyWeight J) D)
    (late : ∀ i : Edge d, J.bound 1 i < h) (hh : 0<h)
    (envelope : H.envelope (supplyWeight J) D c e h ≤ 1)
    {X : M Int d} {l p : List (M Int d)} {initial : Nat}
    (assignR : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (h0 : 0<initial)
    (front : MatrixRoute H.bridge.src initial (I -ₘ adjacency (J.table R)) (H.frame X) p)
    (prefix_control : ∀ Z∈p, J.Close R (read_presentation Z) ∨ J.Close Q (read_presentation Z))
    (route : H.LogicalRoute h X (I -ₘ L.coarse (adjacency Q)) l)
    (size : ∀ Z∈l, NormBound (supplyWeight J) c (castMatrix (K:=Rat) Z))
    (close : ∀ Z∈l, NormBound (supplyWeight J) e
      (castMatrix (K:=Rat) (Z -ₘ (I -ₘ L.coarse (adjacency Q))))) :
    Topology.Conjugate A0 B0 := by
  have fst : H.frame (I -ₘ L.coarse V)=I -ₘ adjacency (J.table R) := by
    calc
      _ = H.frame (I -ₘ L.coarse (adjacency R)) := congrArg (fun X=>H.frame (I -ₘ L.coarse X)) original
      _ = _ := H.frame_table J proj bridge a assignR (congrArg (L.D (K:=Int)) original.symm)
  have lst := H.frame_table J proj bridge b assignQ moved
  have sr : SupplierRow H.bridge.src H.physical (H.frame X) := by
    rw [←H.frame_start, fst]; exact front.same
  have rp := Rat.le_of_lt (supplyWeight_pos J)
  obtain ⟨t,path,_,bd⟩ := H.lift_route route chart rp (Rat.le_of_lt (supplyWeight_lt J))
    dp cp ep poly sr sameS sameR size close
  rw [lst] at path
  have ids : ∀ i j, (H.frame X) i j 0=I i j 0 :=
    fun i j => (front.early i j 0 h0).symm.trans (identity_zero (J.table R) i j)
  have supplier : H.bridge.src=J.s := by rw [←bridge]; rfl
  have tail := path.compare hh supplier ids (read_table (J.table Q))
    (H:=J) (R:=R) (Q:=Q) (fun Z hz=>Or.inr (close_of_norm J (path.late_sources Z hz) late (by
      have x := bd Z hz; rw [lst] at x
      exact fun _ i=>Rat.le_trans (x _ i) envelope)))
  have k := front.prepend h0 supplier (identity_zero (J.table R)) prefix_control tail
  rw [read_table] at k
  exact J.conjugate src dst a b same k

end ProtectedHub
end SFTDimension.HubChart
