import SFTDimension.ShearMoves
import SFTDimension.PhaseTube

/-! Scheduling signed transfer on the actual connector table. Sparse
cells impose directed difference constraints, including loops, with no
reserve. Reserved cells are handled by uniform interpolation. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeSum Signed PhaseTube
variable {d e : Nat} {β : Type} {P : Mat d d} {Q : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

private theorem byEntry {R S : ZMat d e} (h : ∀ i j, R.entry i j = S.entry i j) : R=S := by
  have eq : R.entry=S.entry := funext fun i=>funext (h i)
  exact R.expand.symm.trans ((congrArg ZMat.ofRows eq).trans S.expand)

private theorem add_base (C : Idx d e → Int) (h : ∀ j, 0 ≤ C j) (Z : Mat d e) :
    decode (fun j => C j + val Z j) = plus (decode C) Z := by
  apply val_ext
  intro j
  rw [val_decode (Int.add_nonneg (h j) (val_nonneg Z j))]
  change C j + val Z j = val (decode C) j + val Z j
  rw [val_decode (h j)]

private theorem positive (Z : Idx d e → Int) (U : Mat d e)
    (hq : ∀ j, val (U.thenM Q) j ≤ Z j) :
    Moves P Q (decode Z) (decode (fun j => Z j + delta P Q U j)) (integral U) := by
  let C := fun j => Z j - val (U.thenM Q) j
  have hc : ∀ j, 0 ≤ C j := fun j => Int.sub_nonneg.mpr (hq j)
  have a : Z = fun j => C j + val (U.thenM Q) j := by funext j; simp [C]
  have b : (fun j => Z j + delta P Q U j) = fun j => C j + val (P.thenM U) j := by
    funext j; simp only [C,delta]; omega
  rw [b,a,add_base _ hc,add_base _ hc]
  exact Moves.plus _ _

private theorem negative (Z : Idx d e → Int) (U : Mat d e)
    (hp : ∀ j, val (P.thenM U) j ≤ Z j) :
    Moves P Q (decode Z) (decode (fun j => Z j - delta P Q U j)) (zneg (integral U)) := by
  let C := fun j => Z j - val (P.thenM U) j
  have hc : ∀ j, 0 ≤ C j := fun j => Int.sub_nonneg.mpr (hp j)
  have a : Z = fun j => C j + val (P.thenM U) j := by funext j; simp [C]
  have b : (fun j => Z j - delta P Q U j) = fun j => C j + val (U.thenM Q) j := by
    funext j; simp only [C,delta]; omega
  rw [b,a,add_base _ hc,add_base _ hc]
  exact (Moves.plus _ _).symm

variable [DecidableEq β] {L : List β} {E : β → β → Prop} {w : β → β → Int}

private theorem alter {α : Type} (L : List β) (nd : L.Nodup) (v : β → α → Int)
    (x : β → Int) (i : β) (r : Int) (a : α) :
    SumAt L v (change x i r) a = SumAt L v x a + if i ∈ L then r * v i a else 0 := by
  unfold SumAt
  induction L with
  | nil => simp
  | cons j l ih =>
    obtain ⟨no,k⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih k,List.map_cons,List.sum_cons]
    by_cases h : i = j
    · subst j; simp [change,no,Int.add_mul]; omega
    · rw [show change x i r j = x j by simp [change,Ne.symm h]]
      simp only [List.mem_cons,h,false_or]; omega

private theorem alter_all {α : Type} (all : ∀ i, i ∈ L) (nd : L.Nodup) (v : β → α → Int)
    (x : β → Int) (i : β) (r : Int) (a : α) :
    SumAt L v (change x i r) a = SumAt L v x a + r * v i a := by
  rw [alter L nd,if_pos (all i)]

def changeMat (L : List β) (u : β → Mat d e) (x y : β → Int) : ZMat d e :=
  ZMat.ofRows fun i j => SumAt L (fun k => val (u k)) y (i,j) -
    SumAt L (fun k => val (u k)) x (i,j)

private def Route (L : List β) (u : β → Mat d e) (P : Mat d d) (Q : Mat e e)
    (Z : (β → Int) → Idx d e → Int) (x y : β → Int) :=
  Moves P Q (decode (Z x)) (decode (Z y)) (changeMat L u x y)

omit [DecidableEq β] in
private theorem route_refl (L : List β) (u : β → Mat d e) (P : Mat d d) (Q : Mat e e)
    (Z : (β → Int) → Idx d e → Int) (x : β → Int) : Route L u P Q Z x x := by
  have eq : changeMat L u x x = integral (zero d e) := by
    apply byEntry; intro i j
    rw [changeMat,ZMat.entry_ofRows,Int.sub_self]
    rfl
  unfold Route; rw [eq]; exact .refl _

omit [DecidableEq β] in
private theorem route_trans (u : β → Mat d e) (Z : (β → Int) → Idx d e → Int)
    (x y z : β → Int) (h : Route L u P Q Z x y) (k : Route L u P Q Z y z) :
    Route L u P Q Z x z := by
  have eq : changeMat L u x z = zadd (changeMat L u x y) (changeMat L u y z) := by
    apply byEntry; intro i j
    change _ = (changeMat L u x y).entry i j + (changeMat L u y z).entry i j
    simp only [changeMat,ZMat.entry_ofRows]; omega
  unfold Route; rw [eq]; exact h.trans k

def table (L : List β) (u : β → Mat d e) (P : Mat d d) (Q : Mat e e)
    (X : Mat d e) (x : β → Int) (j : Idx d e) : Int :=
  val X j + SumAt L (fun k => delta P Q (u k)) x j

private theorem route_step (all : ∀ i, i ∈ L) (nd : L.Nodup) (u : β → Mat d e)
    (x : β → Int) (i : β) (r : Int)
    (h : (r=1 ∧ ∀ j, val ((u i).thenM Q) j ≤ table L u P Q X x j) ∨
         (r= -1 ∧ ∀ j, val (P.thenM (u i)) j ≤ table L u P Q X x j)) :
    Route L u P Q (table L u P Q X) x (change x i r) := by
  unfold Route
  rcases h with ⟨rfl,a⟩|⟨rfl,a⟩
  · have eq : changeMat L u x (change x i 1) = integral (u i) := by
      apply byEntry; intro b c; rw [changeMat,ZMat.entry_ofRows,alter_all all nd,Int.one_mul]
      change _ = val (u i) (b,c); omega
    have t : table L u P Q X (change x i 1) = fun j => table L u P Q X x j + delta P Q (u i) j := by
      funext j; unfold table; rw [alter_all all nd,Int.one_mul]; omega
    rw [eq,t]; exact positive _ _ a
  · have eq : changeMat L u x (change x i (-1)) = zneg (integral (u i)) := by
      apply byEntry; intro b c; rw [changeMat,ZMat.entry_ofRows,alter_all all nd,Int.neg_mul,Int.one_mul]
      change _ = -val (u i) (b,c); omega
    have t : table L u P Q X (change x i (-1)) = fun j => table L u P Q X x j - delta P Q (u i) j := by
      funext j; unfold table; rw [alter_all all nd,Int.neg_mul,Int.one_mul]; omega
    rw [eq,t]; exact negative _ _ a

omit [DecidableEq β] in
private theorem zero_sum {α : Type} (L : List β) (v : β → α → Int) (a : α) :
    SumAt L v (fun _ => 0) a = 0 := by
  unfold SumAt
  induction L with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.sum_cons,Int.zero_mul,Int.zero_add,ih]

/-- Every connector cell is either reserved, unused or a sparse cell
receiving from one transfer and supplying another (possibly the same one). -/
def Sparse (L : List β) (u : β → Mat d e) (P : Mat d d) (Q : Mat e e) (X : Mat d e)
    (E : β → β → Prop) (w : β → β → Int) (j : Idx d e) : Prop :=
  (∀ i, val (P.thenM (u i)) j = 0 ∧ val ((u i).thenM Q) j = 0) ∨
  ∃ a c, E a c ∧ (∀ x, table L u P Q X x j = w a c + x a - x c) ∧
    ∀ i, val (P.thenM (u i)) j = (if i=a then 1 else 0) ∧
      val ((u i).thenM Q) j = (if i=c then 1 else 0)

private theorem spare (u : β → Mat d e) (j : Idx d e) (h : Sparse L u P Q X E w j)
    (x : β → Int) (i : β) (r : Int) (ok : PhaseTube.Feasible E w x) (fire : Fire E w x i r) :
    (r = 1 → val ((u i).thenM Q) j ≤ table L u P Q X x j) ∧
    (r = -1 → val (P.thenM (u i)) j ≤ table L u P Q X x j) := by
  rcases h with m|⟨a,c,e,t,k⟩
  · have z : SumAt L (fun k => delta P Q (u k)) x j = 0 := by
      unfold SumAt
      induction L with
      | nil => simp
      | cons k l ih => simp only [List.map_cons,List.sum_cons,ih]; unfold delta; rw [(m k).1,(m k).2]; simp
    rw [table,z,(m i).1,(m i).2]
    have := val_nonneg X j
    omega
  · rw [t,(k i).1,(k i).2]
    have := ok a c e
    constructor
    · intro hr; split
      · next eq =>
        subst i
        rcases fire with ⟨_,f⟩|⟨_,_⟩
        · have := f a e; omega
        · omega
      · omega
    · intro hr; split
      · next eq =>
        subst i
        rcases fire with ⟨_,_⟩|⟨_,f⟩
        · omega
        · have := f c e; omega
      · omega

/-- Sufficient reserve for exact signed transfer, independent of the
size or signs of the coefficients g. The list enumerates the generators
once each. Their matrices need not be matrix units. -/
theorem mixed (u : β → Mat d e) (all : ∀ i, i ∈ L) (nd : L.Nodup)
    (s : Strict E w) (hw : ∀ a c, E a c → 0 ≤ w a c)
    (g : β → Int) (hg : PhaseTube.Feasible E w g)
    (b : Int) (big : Idx d e → Prop)
    (cap : ∀ i j, big j → val (P.thenM (u i)) j ≤ b ∧ val ((u i).thenM Q) j ≤ b)
    (small : ∀ j, ¬ big j → Sparse L u P Q X E w j)
    (start : ∀ j, big j → b + (L.length : Int)*(b+b) ≤ val X j)
    (finish : ∀ j, big j → b + (L.length : Int)*(b+b) ≤ val Y j)
    (target : ∀ j, table L u P Q X g j = val Y j)
    (transfer : ∀ i j, T.entry i j = SumAt L (fun k => val (u k)) g (i,j)) :
    Moves P Q X Y T := by
  let Z := table L u P Q X
  let v := fun i (j : {j // big j}) => delta P Q (u i) j.val
  let z := fun j : {j // big j} => val X j.val
  have bound (i) (_ : i ∈ L) (j : {j // big j}) : -b ≤ v i j ∧ v i j ≤ b := by
    have := cap i _ j.property
    have := val_nonneg (P.thenM (u i)) j.val
    have := val_nonneg ((u i).thenM Q) j.val
    unfold v delta
    omega
  have step (x i r) (clear : Clear L v b z x) (ok : PhaseTube.Feasible E w x) (fire : Fire E w x i r) :
      Route L u P Q Z x (change x i r) := by
    apply route_step all nd
    have safe (j) : (r = 1 → val ((u i).thenM Q) j ≤ Z x j) ∧
        (r = -1 → val (P.thenM (u i)) j ≤ Z x j) := by
      by_cases a : big j
      · have ge : b ≤ Z x j := clear ⟨j,a⟩
        exact ⟨fun _ => Int.le_trans (cap i j a).2 ge,fun _ => Int.le_trans (cap i j a).1 ge⟩
      exact spare u j (small j a) x i r ok fire
    rcases fire with ⟨m,_⟩|⟨m,_⟩
    · exact .inl ⟨m,fun j => (safe j).1 m⟩
    · exact .inr ⟨m,fun j => (safe j).2 m⟩
  have endok (j : {j // big j}) : b + (L.length : Int)*(b+b) ≤ z j + SumAt L v g j := by
    change _ ≤ table L u P Q X g j.val
    rw [target]; exact finish _ j.property
  have path := PhaseTube.interpolate all s hw hg v b bound z (fun j => start _ j.property)
    endok (Route L u P Q Z) (route_refl _ _ _ _ _) (route_trans _ _) step
  have e : Z (fun _ => 0) = val X := by
    funext j; unfold Z table; rw [zero_sum,Int.add_zero]
  have t : changeMat L u (fun _ => 0) g = T := by
    apply byEntry; intro i j
    rw [changeMat,ZMat.entry_ofRows,zero_sum,Int.sub_zero,transfer]
  unfold Route at path
  rwa [e,show Z g = val Y from funext target,t,decode_val,decode_val] at path
private theorem splitZ {f : Nat} (J : ZMat d f) :
    ∃ A B : Mat d f, ∀ x i, J x i = A x i + -(B x i) := by
  let A := matrix fun i j => (J.entry i j).toNat
  let B := matrix fun i j => (-(J.entry i j)).toNat
  refine ⟨A,B,?_⟩
  intro x
  induction x using vec_ind with
  | hz => simp
  | he i =>
    intro j
    rw [←mult_cast,←mult_cast]
    change J.entry i j = _
    simp only [A,B,mult_matrix]
    omega
  | ha x y a b =>
    intro i
    rw [J.add,A.add,B.add,a,b]
    omega
  | hn x a =>
    intro i
    rw [J.neg,A.neg,B.neg,a]
    omega
private theorem finite_bound {α : Type} (l : List α) (F : α → Int) :
    ∃ b : Int, 0 ≤ b ∧ ∀ x ∈ l, F x ≤ b := by
  induction l with
  | nil => exact ⟨0, by omega, by simp⟩
  | cons a t ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨max b (F a), by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · omega
    · have := h x m; omega

private theorem reserve (P : Mat d d) (Q : Mat e e) :
    ∃ b : Int, 0 ≤ b ∧ ∀ i j : Idx d e,
      val (P.thenM (unit i)) j ≤ b ∧ val ((unit i).thenM Q) j ≤ b := by
  let l := (cells d e).flatMap fun i => (cells d e).map fun j => (i,j)
  obtain ⟨b,hb,h⟩ := finite_bound l (fun p =>
    max (val (P.thenM (unit p.1)) p.2) (val ((unit p.1).thenM Q) p.2))
  refine ⟨b,hb,?_⟩
  intro i j
  have t := h (i,j) (List.mem_flatMap.mpr ⟨i,mem_cells _,List.mem_map.mpr ⟨j,mem_cells _,rfl⟩⟩)
  dsimp only at t
  omega

def entries (T : ZMat d e) (j : Idx d e) := T.entry j.1 j.2

private theorem sum_split {U V : Mat d e}
    (eq : ∀ x i, T x i = U x i + -(V x i))
    (v : Idx d e → Idx d e → Int) (j : Idx d e) :
    SumAt (cells d e) v (entries T) j = SumAt (cells d e) v (val U) j -
      SumAt (cells d e) v (val V) j := by
  unfold SumAt
  induction cells d e with
  | nil => simp
  | cons i l ih =>
    have k : entries T i = val U i + -val V i := eq _ _
    rw [List.map_cons,List.sum_cons,k,Int.add_mul,Int.neg_mul,ih,
      List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

theorem unit_transfer (T : ZMat d e) (i j) :
    T.entry i j = SumAt (cells d e) (fun k => val (unit k)) (entries T) (i,j) := by
  obtain ⟨U,V,eq⟩ := splitZ T
  rw [sum_split eq]
  change T (unitVec i) j = _ - _
  rw [eq]
  change val U (i,j) + -val V (i,j) = _ - _
  unfold SumAt
  rw [← basis,← basis]; omega

theorem unit_table (bal : ∀ x j, Y x j = X x j + T (P x) j - Q (T x) j)
    (j : Idx d e) : table (cells d e) unit P Q X (entries T) j = val Y j := by
  obtain ⟨U,V,eq⟩ := splitZ T
  rw [table,sum_split eq]
  unfold SumAt
  rw [← expand,← expand]
  have h := bal (unitVec j.1) j.2
  rw [eq,show T (unitVec j.1) = fun i => U (unitVec j.1) i + -V (unitVec j.1) i from
    funext (eq _),Q.add,Q.neg] at h
  simp only [delta,val,Mat.thenM]
  omega

/-- No sparse cells. This strengthens the unmarked Bridge.thick
conclusion to an exact cumulative transfer. -/
theorem thick (P : Mat d d) (Q : Mat e e) :
    ∃ M : Int, ∀ (X Y : Mat d e) (T : ZMat d e),
      (∀ x j, Y x j = X x j + T (P x) j - Q (T x) j) →
      (∀ j, M ≤ val X j) → (∀ j, M ≤ val Y j) → Moves P Q X Y T := by
  obtain ⟨b,_,h⟩ := reserve P Q
  refine ⟨b + ((cells d e).length : Int)*(b+b),?_⟩
  intro X Y T bal hx hy
  exact mixed (E:=fun _ _ => False) (w:=fun _ _ => 0) unit mem_cells (nodup_cells d e)
    ⟨1,fun _ => 0,by omega,fun _ _ e => e.elim⟩ (fun _ _ e => e.elim)
    (entries T) (fun _ _ e => e.elim) b (fun _ => True) (fun i j _ => h i j)
    (fun _ no => False.elim (no trivial)) (fun j _ => hx j) (fun j _ => hy j)
    (unit_table bal) (unit_transfer T)

#print axioms mixed
#print axioms thick
end SFTDimension.Shear
