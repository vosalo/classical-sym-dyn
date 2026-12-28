import SFTDimension.BridgeImageEncoding
import SFTDimension.BridgeSum
import SFTDimension.SignedTrace

import SFTDimension.Components
/-!
Each colored connecting block supplies a trace probe. Using one helper
source per matrix unit and a principal source, we can force the same
source/sink action exactly, with no stable semisimplicity condition.
All statements below concern actual nonnegative integer matrices.
See MULTIBRIDGE-IMAGE-ENCODING-2026-12-24.md for the graph construction.
-/
namespace SFTDimension.MultiBridgeImage
open Bipartite Dim Bridge BridgeSum
variable {d e : Nat}

def tr (M : Mat d d) : Int := Signed.trZ (Signed.integral M)

theorem tr_eq (M : Mat d d) :
    tr M = ((List.finRange d).map fun i => val M (i,i)).sum := rfl

theorem tr_swap (P Q : Mat d d) : tr (P.thenM Q) = tr (Q.thenM P) :=
  Signed.trZ_swap (Signed.integral P) (Signed.integral Q)

theorem tr_plus (P Q : Mat d d) : tr (plus P Q) = tr P + tr Q := by
  simp only [tr_eq, val, plus]
  induction List.finRange d with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons] at *
    omega

private theorem list_pick {ι : Type} [DecidableEq ι] (l : List ι)
    (nodup : l.Nodup) (i : ι) (x : Int) :
    (l.map fun j => if j = i then x else 0).sum = if i ∈ l then x else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons,List.sum_cons,ih nd]
    by_cases h : a = i
    · subst a
      simp [nm]
    · have h' : i ≠ a := Ne.symm h
      simp [h,h']

private theorem finRange_nodup (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

/-- Left multiplication by a unit followed by trace extracts the
transpose entry. All indices are arbitrary finite dimensions. -/
theorem tr_probe (M : Mat d d) (i j : Fin d) :
    tr ((unit (i,j)).thenM M) = val M (j,i) := by
  rw [tr_eq]
  have entry (k : Fin d) :
      val ((unit (i,j)).thenM M) (k,k) = if k = i then val M (j,i) else 0 := by
    rw [val_mul]
    by_cases h : k = i
    · subst k
      have he : (List.finRange d).map (fun a =>
          val (unit (i,j)) (i,a) * val M (a,i)) =
          (List.finRange d).map (fun a => if a = j then val M (j,i) else 0) := by
        apply List.map_congr_left
        intro a _
        rw [val_unit]
        by_cases h : a = j <;> simp [h]
      rw [he,list_pick _ (finRange_nodup _),if_pos (List.mem_finRange _)]
      simp
    · rw [if_neg h]
      have he : (List.finRange d).map (fun a =>
          val (unit (i,j)) (k,a) * val M (a,k)) =
          (List.finRange d).map (fun _ => (0:Int)) := by
        apply List.map_congr_left
        intro a _
        rw [val_unit]
        simp [h]
      rw [he]
      induction List.finRange d <;> simp_all
  rw [List.map_congr_left (fun k _ => entry k),
      list_pick _ (finRange_nodup _),if_pos (List.mem_finRange _)]

variable {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d} {m : Nat}

/-- Multiplication by the given reverse SE factor and cancellation of
the commutator under the ordinary integral trace gives the required
probe identity. No spectral, injectivity, or positivity beyond the
matrix model is used. -/
theorem probe_identity {D X : Mat d d} {T E : Mat d e}
    (se : SE A B R S m)
    (eq : plus (A.thenM T) (X.thenM E) =
      plus (D.thenM (X.thenM R)) (T.thenM B)) :
    tr (X.thenM (E.thenM S)) =
      tr (X.thenM ((A.pow m).thenM D)) := by
  have ep : plus (A.thenM (T.thenM S)) (X.thenM (E.thenM S)) =
      plus (D.thenM (X.thenM (A.pow m))) ((T.thenM S).thenM A) := by
    apply Mat.ext
    funext x j
    have q := congrArg (fun U : Mat d e => S (U x) j) eq
    simpa only [plus,Mat.thenM,S.add,se.rs,se.backward] using q
  have h := congrArg tr ep
  rw [tr_plus,tr_plus,tr_swap A (T.thenM S),
      tr_swap D (X.thenM (A.pow m))] at h
  change tr ((T.thenM S).thenM A) + tr (X.thenM (E.thenM S)) = tr (X.thenM ((A.pow m).thenM D)) + tr ((T.thenM S).thenM A) at h
  omega

/-- The helper sources have the same unit label on every edge to a
sink, and the principal source uses each unit once on its outgoing
edges. Off-diagonal equations from a single ambient transport then
force exact alignment at stage m. -/
theorem aligned {D : Mat d d} {H : Fin d × Fin d → Mat d d}
    {E : Fin d × Fin d → Mat d e}
    {T : Fin d × Fin d → Mat d e}
    {V : (Fin d × Fin d) → (Fin d × Fin d) → Mat d e}
    (se : SE A B R S m)
    (commD : ∀ x, D (A x) = A (D x))
    (principal : ∀ u, plus (A.thenM (T u)) ((unit u).thenM (E u)) =
      plus (D.thenM ((unit u).thenM R)) ((T u).thenM B))
    (helper : ∀ v u, plus (A.thenM (V v u)) ((unit v).thenM (E u)) =
      plus ((H v).thenM ((unit v).thenM R)) ((V v u).thenM B)) :
    ∀ u, (D.thenM R).thenM (B.pow m) = (E u).thenM (B.pow m) := by
  have same (u w : Fin d × Fin d) : (E u).thenM S = (E w).thenM S := by
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    funext j
    have a := probe_identity se (helper (j,i) u)
    have b := probe_identity se (helper (j,i) w)
    rw [tr_probe] at a b
    simpa only [val] using a.trans b.symm
  have exactMatch (u : Fin d × Fin d) : (E u).thenM S = (A.pow m).thenM D := by
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    funext j
    have p := probe_identity se (principal (j,i))
    rw [tr_probe,tr_probe] at p
    have h := congrArg (fun M => val M (i,j)) (same u (j,i))
    exact h.trans p
  intro u
  apply Mat.ext
  funext x
  have h := congrArg (fun M : Mat d d => R (M x)) (exactMatch u)
  change R (S (E u x)) = R (D (A.pow m x)) at h
  rw [se.sr,Dim.commute_pow D commD,Dim.commute_pow R se.forward] at h
  exact h.symm

/-- The arithmetic extraction implies a path inducing the prescribed
time-one action whenever the diagonal blocks are actual products. -/
theorem realized {U : Iso A B} {k : Nat}
    {D : Mat d d} {H : Fin d × Fin d → Mat d d}
    {E : Fin d × Fin d → Mat d e}
    {T : Fin d × Fin d → Mat d e}
    {V : (Fin d × Fin d) → (Fin d × Fin d) → Mat d e}
    (ha : 0 < d) (se : SE A B R S m) (rep : Represents U.act R k)
    (pD : Product A A D) (pE : ∀ u, Product A B (E u))
    (principal : ∀ u, plus (A.thenM (T u)) ((unit u).thenM (E u)) =
      plus (D.thenM ((unit u).thenM R)) ((T u).thenM B))
    (helper : ∀ v u, plus (A.thenM (V v u)) ((unit v).thenM (E u)) =
      plus ((H v).thenM ((unit v).thenM R)) ((V v u).thenM B)) :
    Path A B U.act := by
  obtain ⟨_,_,hd⟩ := BridgeProducts.shift_equivalence pD
  let u : Fin d × Fin d := (⟨0,ha⟩,⟨0,ha⟩)
  exact BridgeImageEncoding.reverse_aligned rep pD (pE u)
    (aligned se hd.forward principal helper u)

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite Dim Bridge
variable {d e f : Nat}

/-- Upper-right block of a power, including the zero-length power. -/
def bridgePower (P : Mat d d) (X : Mat d e) (Q : Mat e e) : Nat → Mat d e
  | 0 => zero d e
  | n+1 => plus ((P.pow n).thenM X) ((bridgePower P X Q n).thenM Q)

theorem power_upper (P : Mat d d) (X : Mat d e) (Q : Mat e e) (n : Nat) :
    (upper P X Q).pow n = upper (P.pow n) (bridgePower P X Q n) (Q.pow n) := by
  induction n with
  | zero =>
    apply Mat.ext
    funext x j
    cases j using Fin.addCases with
    | left j => simp [Mat.pow,Mat.id,upper,top,cat]
    | right j => simp [Mat.pow,Mat.id,upper,bot,cat,bridgePower,zero]
  | succ n ih =>
    change ((upper P X Q).pow n).thenM (upper P X Q) = _
    rw [ih,product]
    rfl

theorem distribute_right (X Y : Mat d e) (J : Mat e f) :
    (plus X Y).thenM J = plus (X.thenM J) (Y.thenM J) := by
  apply Mat.ext
  funext x j
  change J (fun i => X x i + Y x i) j = _
  rw [J.add]
  rfl

theorem power_transport (P : Mat d d) (X : Mat d e)
    (Q : Mat e e) (Q' : Mat f f) (J : Mat e f)
    (comm : Q.thenM J = J.thenM Q') (n : Nat) :
    bridgePower P (X.thenM J) Q' n = (bridgePower P X Q n).thenM J := by
  induction n with
  | zero => simp [bridgePower]
  | succ n ih =>
    rw [bridgePower,bridgePower,ih,distribute_right]
    change plus (((P.pow n).thenM X).thenM J)
      ((bridgePower P X Q n).thenM (J.thenM Q')) =
      plus (((P.pow n).thenM X).thenM J)
        ((bridgePower P X Q n).thenM (Q.thenM J))
    rw [comm]

/-- Every transport of a connecting block along an ordinary SE of
the sink gives an ordinary SE of the full two-block graphs. This
does NOT assert SSE. All auxiliary source blocks may be grouped
into P, and all sink blocks into Q,Q'. -/
theorem grouped_shift_equivalence (P : Mat d d) (X : Mat d e)
    {Q : Mat e e} {Q' : Mat f f} {J : Mat e f} {K : Mat f e} {m : Nat}
    (se : SE Q Q' J K m) :
    SE (upper P X Q) (upper P (X.thenM J) Q')
      (upper (Mat.id d) (zero d f) J)
      (upper (P.pow m) (bridgePower P X Q m) K) m := by
  have eqJ : Q.thenM J = J.thenM Q' := Mat.ext (funext se.forward)
  have eqK : Q'.thenM K = K.thenM Q := Mat.ext (funext se.backward)
  have jk : J.thenM K = Q.pow m := Mat.ext (funext se.rs)
  have kj : K.thenM J = Q'.pow m := Mat.ext (funext se.sr)
  have turn : (upper P X Q).thenM ((upper P X Q).pow m) =
      ((upper P X Q).pow m).thenM (upper P X Q) := by
    exact Mat.ext (funext (fun x => (upper P X Q).pow_turn m x))
  rw [power_upper,product,product] at turn
  obtain ⟨eqP,eqY,_⟩ := BridgeDecompose.upper_injective turn
  constructor
  · intro x
    have h : (upper P X Q).thenM (upper (Mat.id d) (zero d f) J) =
        (upper (Mat.id d) (zero d f) J).thenM (upper P (X.thenM J) Q') := by
      simp only [product,eqJ,times_id,id_times,times_zero,zero_times,zero_left,zero_right]
    exact congrArg (fun U : Mat (d+e) (d+f) => U x) h
  · intro y
    have h : (upper P (X.thenM J) Q').thenM
        (upper (P.pow m) (bridgePower P X Q m) K) =
        (upper (P.pow m) (bridgePower P X Q m) K).thenM (upper P X Q) := by
      rw [product,product,eqP,eqK]
      change upper ((P.pow m).thenM P)
        (plus (P.thenM (bridgePower P X Q m)) (X.thenM (J.thenM K)))
        (K.thenM Q) = _
      rw [jk,eqY]
    exact congrArg (fun U : Mat (d+f) (d+e) => U y) h
  · intro x
    have h : (upper (Mat.id d) (zero d f) J).thenM
        (upper (P.pow m) (bridgePower P X Q m) K) =
        (upper P X Q).pow m := by
      simp only [product,power_upper,jk,id_times,zero_times,zero_right]
    exact congrArg (fun U : Mat (d+e) (d+e) => U x) h
  · intro y
    have h : (upper (P.pow m) (bridgePower P X Q m) K).thenM
        (upper (Mat.id d) (zero d f) J) =
        (upper P (X.thenM J) Q').pow m := by
      simp only [product,power_upper,kj,times_id,times_zero,zero_left,
        power_transport P X Q Q' J eqJ]
    exact congrArg (fun U : Mat (d+f) (d+f) => U y) h

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite Bridge BridgeTransport BridgeUnpad BridgeDecompose

/-- Coordinate projection along an arbitrary injection. -/
def take {d n : Nat} (r : Fin n → Fin d) : Mat d n where
  act x i := x (r i)
  add _ _ _ := rfl
  pos _ h i := h (r i)

/-- Coordinate inclusion along an arbitrary injection. -/
def put {d n : Nat} (r : Fin n → Fin d) : Mat n d where
  act x j := ((List.finRange n).map fun i => if r i = j then x i else 0).sum
  add x y j := by
    induction List.finRange n with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons] at *
      split <;> omega
  pos x h j := by
    dsimp only
    induction List.finRange n with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      have gi := h i
      split <;> omega

theorem put_image {d n : Nat} {r : Fin n → Fin d} (hr : Function.Injective r)
    (x : Vec n) (i : Fin n) : put r x (r i) = x i := by
  change ((List.finRange n).map fun a => if r a = r i then x a else 0).sum = _
  have eq : (List.finRange n).map (fun a => if r a = r i then x a else 0) =
      (List.finRange n).map (fun a => if a = i then x i else 0) := by
    apply List.map_congr_left
    intro a _
    by_cases h : a = i
    · subst a; simp
    · simp [h,show r a ≠ r i from fun g => h (hr g)]
  rw [eq,list_pick _ (finRange_nodup _),if_pos (List.mem_finRange _)]

theorem put_outside {d n : Nat} {r : Fin n → Fin d}
    (x : Vec n) (j : Fin d) (hj : ∀ i, r i ≠ j) : put r x j = 0 := by
  change ((List.finRange n).map fun i => if r i = j then x i else 0).sum = _
  simp only [if_neg (hj _)]
  induction List.finRange n <;> simp_all

theorem retract {d n : Nat} {r : Fin n → Fin d} (hr : Function.Injective r) :
    (put r).thenM (take r) = Mat.id n := by
  apply Mat.ext
  funext x i
  exact put_image hr x i

theorem take_unit {d n : Nat} {r : Fin n → Fin d} (hr : Function.Injective r)
    (i : Fin n) : take r (unitVec (r i)) = unitVec i := by
  funext j
  change unitVec (r i) (r j) = unitVec i j
  by_cases h : j = i
  · subst j; simp [unitVec]
  · simp [unitVec,Ne.symm h,show r i ≠ r j from fun g => h (hr g.symm)]

theorem take_unit_outside {d n : Nat} {r : Fin n → Fin d}
    (i : Fin d) (hi : ∀ j, r j ≠ i) : take r (unitVec i) = fun _ => 0 := by
  funext j
  change unitVec i (r j) = 0
  simp [unitVec,Ne.symm (hi j)]

/-- A cut mask is exactly the zero-padded submatrix, without the
restriction that the kept coordinates lie in a contiguous interval. -/
theorem mask_block {d e n m : Nat} {r : Fin n → Fin d} {s : Fin m → Fin e}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (p : Fin d → Bool) (q : Fin e → Bool) (c : Bool)
    (hp : ∀ i, p i = c ↔ ∃ a, r a = i)
    (hq : ∀ j, q j = c ↔ ∃ b, s b = j) (M : Mat d e) :
    mask p q c M = ((take r).thenM (block M r s)).thenM (put s) := by
  apply mult_ext
  intro i j
  rw [mult_mask]
  change (if p i = c ∧ q j = c then mult M i j else 0) =
    (put s ((block M r s) (take r (unitVec i))) j).toNat
  by_cases a : ∃ k, r k = i
  · obtain ⟨k,rfl⟩ := a
    have pi := (hp _).mpr ⟨k,rfl⟩
    rw [take_unit hr]
    by_cases b : ∃ l, s l = j
    · obtain ⟨l,rfl⟩ := b
      have qj := (hq _).mpr ⟨l,rfl⟩
      rw [put_image hs,if_pos ⟨pi,qj⟩]
      exact (block_mult M r s k l).symm
    · rw [put_outside _ _ (fun l h => b ⟨l,h⟩),if_neg (fun h => b ((hq _).mp h.2))]
      rfl
  · rw [take_unit_outside i (fun k h => a ⟨k,h⟩),
      (block M r s).zero,(put s).zero,if_neg (fun h => a ((hp _).mp h.1))]
    rfl

/-- Exact projected product extracted from a general successor cut.
The retained parts may be arbitrary coordinate subsets. -/
theorem restrict_mask_product {d e n m : Nat} {r : Fin n → Fin d} {s : Fin m → Fin e}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (p : Fin d → Bool) (q : Fin e → Bool) (c : Bool)
    (hp : ∀ i, p i = c ↔ ∃ a, r a = i)
    (hq : ∀ j, q j = c ↔ ∃ b, s b = j)
    {A : Mat d d} {B : Mat e e} {W : Mat d e}
    (h : Product (mask p p c A) (mask q q c B) (mask p q c W)) :
    Product (block A r r) (block B s s) (block W r s) := by
  rw [mask_block hr hr p p c hp hp,mask_block hs hs q q c hq hq,
      mask_block hr hs p q c hp hq] at h
  exact unpad_product (retract hr) (retract hs) h

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite BridgeTransport Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {p : Fin d → Bool} {c : Bool} {i j : Fin d}

theorem reach_closed (hp : Closed p A) (h : Reach A i j) (hi : p i = true) :
    p j = true := by
  induction h with
  | edge h => exact hp _ _ hi h
  | step h _ _ ih => exact ih (hp _ _ hi h)

/-- Every nonempty path in a cut mask stays within the retained set. -/
theorem reach_of_mask (h : Reach (mask p p c A) i j) :
    Reach A i j ∧ p i = c ∧ p j = c := by
  induction h with
  | edge h =>
    rw [mult_mask] at h
    split at h
    next he => exact ⟨Route.edge h,he⟩
    next => omega
  | step h m _ ih =>
    rw [mult_mask] at h
    split at h
    next he => exact ⟨Route.step h m ih.1,he.1,ih.2.2⟩
    next => omega

/-- A path whose endpoints survive a closed cut survives everywhere,
on either side of the cut. -/
theorem reach_in_mask (hp : Closed p A) (h : Reach A i j)
    (hi : p i = c) (hj : p j = c) :
    Reach (mask p p c A) i j := by
  induction h with
  | edge h =>
    apply Route.edge
    rw [mult_mask,if_pos (And.intro hi hj)]; exact h
  | @step u v w h m tail ih =>
    have hw : p w = c := by
      cases c with
      | true => exact hp _ _ hi h
      | false =>
        cases h' : p w
        · rfl
        · have g := reach_closed hp tail h'
          rw [hj] at g
          contradiction
    exact Route.step (by rw [mult_mask,if_pos (And.intro hi hw)]; exact h)
      m (ih hw hj)

/-- The vertices of a cyclic component lie entirely on one side of
any successor-closed cut. -/
theorem component_cut (hp : Closed p A) (C : Component A)
    {v : Fin d} (hv : v ∈ C.members) (hvc : p v = c) :
    ∀ w ∈ C.members, p w = c := by
  intro w hw
  cases c with
  | true => exact reach_closed hp (Component.internal hv hw) hvc
  | false =>
    cases h : p w
    · rfl
    · have g := reach_closed hp (Component.internal hw hv) h
      rw [hvc] at g
      contradiction

theorem mask_vertices (hp : Closed p A) (_h : Reach A i i) (hi : p i = c) :
    vertices (mask p p c A) i = vertices A i := by
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · intro ⟨a,b⟩
    exact ⟨(reach_of_mask a).1,(reach_of_mask b).1⟩
  · intro ⟨a,b⟩
    have hc : p j = c := by
      cases c with
      | true => exact reach_closed hp a hi
      | false =>
        cases h' : p j
        · rfl
        · have g := reach_closed hp b h'
          rw [hi] at g
          contradiction
    exact ⟨reach_in_mask hp a hi hc,reach_in_mask hp b hc hi⟩

theorem component_from_mask (hp : Closed p A)
    (D : Component (mask p p c A)) :
    ∃ C : Component A, C.members = D.members ∧ ∀ v ∈ C.members, p v = c := by
  obtain ⟨v,hv,eq⟩ := D.spec
  obtain ⟨h,hc,_⟩ := reach_of_mask hv
  let C := Component.atVertex h
  have he : C.members = D.members := (mask_vertices hp h hc).symm.trans eq
  have hm : v ∈ C.members := mem_vertices.mpr ⟨h,h⟩
  exact ⟨C,he,component_cut hp C hm hc⟩

theorem component_into_mask (hp : Closed p A) (C : Component A)
    (hc : ∀ v ∈ C.members, p v = c) :
    ∃ D : Component (mask p p c A), D.members = C.members := by
  obtain ⟨v,hv,eq⟩ := C.spec
  have hm : v ∈ C.members := eq ▸ mem_vertices.mpr ⟨hv,hv⟩
  have hvc := hc v hm
  let D := Component.atVertex (reach_in_mask hp hv hvc hvc)
  exact ⟨D,(mask_vertices hp hv hvc).trans eq⟩

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite BridgeTransport Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {p : Fin d → Bool} {c : Bool}
variable {W : Mat d e}

/-- Extract a genuinely realized component product along either side
of a successor-closed cut, assuming the chosen side is one recurrent
component and the target endpoint has no transient vertices.
The transported retained side is exactly one target component.
No assumptions on the intermediate SSE matrices. -/
theorem transport_component
    (h : Product A B W) (hp : Closed p A)
    (C : Component A) (hpc : ∀ v, p v = c ↔ v ∈ C.members)
    (hrec : ∀ j, Reach B j j) :
    ∃ (q : Fin e → Bool) (D : Component B),
      Closed q B ∧ Carries p q W ∧
      (∀ j, q j = c ↔ j ∈ D.members) ∧
      Product C.matrix D.matrix
        (BridgeDecompose.block W C.members.get D.members.get) ∧
      ∃ (V : Mat e d) (k : Nat), SE A B W V k ∧ Carries q p V := by
  obtain ⟨q,hq,cw,masks,V,k,se,cv⟩ := transport h p hp
  obtain ⟨Cm,heC⟩ := component_into_mask hp C (fun i hi => (hpc i).mpr hi)
  have oldUnique (F : Component (mask p p c A)) : F = Cm := by
    obtain ⟨G,heG,hG⟩ := component_from_mask hp F
    obtain ⟨v,hv⟩ := G.nonempty
    have eq : G = C := Component.eq_of_shared hv ((hpc v).mp (hG v hv))
    apply Component.ext
    rw [←heG,eq,heC]
  obtain ⟨M⟩ := conjugate_matching (AllSFT.conjugate_iff.mpr (masks c).strong)
  let Dm := M.f Cm
  have newUnique (F : Component (mask q q c B)) : F = Dm := by
    rw [← M.right F,oldUnique (M.g F)]
  obtain ⟨D,heD,hD⟩ := component_from_mask hq Dm
  have qD (j : Fin e) : q j = c ↔ j ∈ D.members := by
    refine ⟨fun hj => ?_,hD j⟩
    let F := Component.atVertex (reach_in_mask hq (hrec j) hj hj)
    have hF : j ∈ F.members :=
      mem_vertices.mpr ⟨reach_in_mask hq (hrec j) hj hj,
        reach_in_mask hq (hrec j) hj hj⟩
    rwa [newUnique F,← heD] at hF
  have pr (i : Fin d) : p i = c ↔ ∃ a, C.members.get a = i := by
    exact (hpc i).trans ⟨List.get_of_mem,fun ⟨a,ha⟩ => ha ▸ List.get_mem _ a⟩
  have qr (j : Fin e) : q j = c ↔ ∃ b, D.members.get b = j := by
    exact (qD j).trans ⟨List.get_of_mem,fun ⟨a,ha⟩ => ha ▸ List.get_mem _ a⟩
  refine ⟨q,D,hq,cw,qD,?_,V,k,se,cv⟩
  exact restrict_mask_product C.get_injective D.get_injective p q c pr qr (masks c)

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite Bridge
variable {d e f g : Nat}

/-- Binary block diagonal, including rectangular factors. -/
def diag (P : Mat d f) (Q : Mat e g) : Mat (d+e) (f+g) := upper P (zero d g) Q

theorem diag_mul {u v : Nat} (P : Mat d f) (Q : Mat e g)
    (R : Mat f u) (S : Mat g v) :
    (diag P Q).thenM (diag R S) = diag (P.thenM R) (Q.thenM S) := by
  simp [diag,product]

theorem diag_id (d e : Nat) : diag (Mat.id d) (Mat.id e) = Mat.id (d+e) := by
  have eq := power_upper (Mat.id d) (zero d e) (Mat.id e) 0
  exact eq.symm

theorem diag_pow (P : Mat d d) (Q : Mat e e) (n : Nat) :
    (diag P Q).pow n = diag (P.pow n) (Q.pow n) := by
  induction n with
  | zero => exact (diag_id d e).symm
  | succ n ih =>
    change ((diag P Q).pow n).thenM (diag P Q) = _
    rw [ih,diag_mul]
    rfl

theorem diag_se {A : Mat d d} {B : Mat f f} {C : Mat e e} {D : Mat g g}
    {R : Mat d f} {S : Mat f d} {J : Mat e g} {K : Mat g e} {m : Nat}
    (h : SE A B R S m) (q : SE C D J K m) :
    SE (diag A C) (diag B D) (diag R J) (diag S K) m := by
  have hf1 : A.thenM R = R.thenM B := Mat.ext (funext h.forward)
  have hf2 : C.thenM J = J.thenM D := Mat.ext (funext q.forward)
  have hb1 : B.thenM S = S.thenM A := Mat.ext (funext h.backward)
  have hb2 : D.thenM K = K.thenM C := Mat.ext (funext q.backward)
  have hr1 : R.thenM S = A.pow m := Mat.ext (funext h.rs)
  have hr2 : J.thenM K = C.pow m := Mat.ext (funext q.rs)
  have hs1 : S.thenM R = B.pow m := Mat.ext (funext h.sr)
  have hs2 : K.thenM J = D.pow m := Mat.ext (funext q.sr)
  have hf : (diag A C).thenM (diag R J) = (diag R J).thenM (diag B D) := by
    rw [diag_mul,diag_mul,hf1,hf2]
  have hb : (diag B D).thenM (diag S K) = (diag S K).thenM (diag A C) := by
    rw [diag_mul,diag_mul,hb1,hb2]
  have hrs : (diag R J).thenM (diag S K) = (diag A C).pow m := by
    rw [diag_mul,diag_pow,hr1,hr2]
  have hsr : (diag S K).thenM (diag R J) = (diag B D).pow m := by
    rw [diag_mul,diag_pow,hs1,hs2]
  exact ⟨fun x => congrArg (fun M => M x) hf,fun x => congrArg (fun M => M x) hb,
    fun x => congrArg (fun M => M x) hrs,fun x => congrArg (fun M => M x) hsr⟩

theorem product_diag_right {A : Mat d d} {B : Mat f f} {R : Mat d f}
    (p : Product A B R) (C : Mat e e) :
    Product (diag A C) (diag B C) (diag R (Mat.id e)) := by
  induction p with
  | nil A =>
    rw [diag_id]
    exact .nil _
  | edge h =>
    exact .edge (diag_se h (elementary_of_factors (Mat.id e) C rfl rfl))
  | append a b ih jh =>
    have go := ih.append jh
    rw [diag_mul,times_id] at go
    exact go

theorem product_diag_left {C : Mat e e} {D : Mat g g} {J : Mat e g}
    (p : Product C D J) (A : Mat d d) :
    Product (diag A C) (diag A D) (diag (Mat.id d) J) := by
  induction p with
  | nil C =>
    rw [diag_id]
    exact .nil _
  | edge h =>
    exact .edge (diag_se (elementary_of_factors (Mat.id d) A rfl rfl) h)
  | append a b ih jh =>
    have go := ih.append jh
    rw [diag_mul,times_id] at go
    exact go

/-- Independent finite paths on diagonal blocks need not have the same
length. Identity-forward elementary loops on the unchanged blocks
retain the precise forward product, without an extra time delay. -/
theorem product_diag {A : Mat d d} {B : Mat f f} {C : Mat e e} {D : Mat g g}
    {R : Mat d f} {J : Mat e g}
    (p : Product A B R) (q : Product C D J) :
    Product (diag A C) (diag B D) (diag R J) := by
  have go := (product_diag_right p C).append (product_diag_left q B)
  rw [diag_mul,times_id,id_times] at go
  exact go

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite BridgeTransport Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {W : Mat d e}

/-- Terminal recurrent component, closed under successors. -/
def Terminal (C : Component A) : Prop :=
  ∀ i ∈ C.members, ∀ j, Reach A i j → j ∈ C.members

/-- Initial recurrent component, closed under predecessors. -/
def Initial (C : Component A) : Prop :=
  ∀ j ∈ C.members, ∀ i, Reach A i j → i ∈ C.members

/-- A terminal component's actual product block is extracted from the
given ambient product, not chosen independently by component. -/
theorem extract_terminal (h : Product A B W) (hrec : ∀ j, Reach B j j)
    (C : Component A) (hc : Terminal C) :
    ∃ D : Component B, Terminal D ∧
      Product C.matrix D.matrix
        (BridgeDecompose.block W C.members.get D.members.get) ∧
      (∀ i ∈ C.members, ∀ j, 0 < mult W i j → j ∈ D.members) ∧
      ∃ (V : Mat e d) (k : Nat), SE A B W V k ∧
        ∀ j ∈ D.members, ∀ i, 0 < mult V j i → i ∈ C.members := by
  let p : Fin d → Bool := fun i => decide (i ∈ C.members)
  have cut (i : Fin d) : p i = true ↔ i ∈ C.members := by simp [p]
  have hp : Closed p A := fun i j hi g =>
    (cut j).mpr (hc i ((cut i).mp hi) j (.edge g))
  obtain ⟨q,D,hq,cw,hqD,prod,V,k,se,cv⟩ :=
    transport_component h hp C cut hrec
  refine ⟨D,?_,prod,?_,V,k,se,?_⟩
  · intro j hj l reach
    exact (hqD l).mp (reach_closed hq reach ((hqD j).mpr hj))
  · intro i hi j pos
    exact (hqD j).mp (cw i j ((cut i).mpr hi) pos)
  · intro j hj i pos
    exact (cut i).mp (cv j i ((hqD j).mpr hj) pos)

/-- Dual extraction for an initial recurrent component using the
successor-closed complement cut. -/
theorem extract_initial (h : Product A B W) (hrec : ∀ j, Reach B j j)
    (C : Component A) (hc : Initial C) :
    ∃ D : Component B, Initial D ∧
      Product C.matrix D.matrix
        (BridgeDecompose.block W C.members.get D.members.get) ∧
      (∀ j ∈ D.members, ∀ i, 0 < mult W i j → i ∈ C.members) ∧
      ∃ (V : Mat e d) (k : Nat), SE A B W V k ∧
        ∀ i ∈ C.members, ∀ j, 0 < mult V j i → j ∈ D.members := by
  let p : Fin d → Bool := fun i => decide (i ∉ C.members)
  have cut (i : Fin d) : p i = false ↔ i ∈ C.members := by
    by_cases h : i ∈ C.members <;> simp [p,h]
  have hp : Closed p A := by
    intro i j hi g
    cases hj : p j
    · have h := hc j ((cut j).mp hj) i (.edge g)
      rw [(cut i).mpr h] at hi
      contradiction
    · rfl
  obtain ⟨q,D,hq,cw,hqD,prod,V,k,se,cv⟩ :=
    transport_component h hp C cut hrec
  refine ⟨D,?_,prod,?_,V,k,se,?_⟩
  · intro j hj i reach
    apply (hqD i).mp
    cases hh : q i
    · rfl
    · have g := reach_closed hq reach hh
      rw [(hqD j).mpr hj] at g
      contradiction
  · intro j hj i pos
    apply (cut i).mp
    cases hh : p i
    · rfl
    · have g := cw i j hh pos
      rw [(hqD j).mpr hj] at g
      contradiction
  · intro i hi j pos
    apply (hqD j).mp
    cases hh : q j
    · rfl
    · have g := cv j i hh pos
      rw [(cut i).mpr hi] at g
      contradiction

theorem reach_incoming (h : Reach A i j) : ∃ v, 0 < mult A v j := by
  induction h with
  | edge h => exact ⟨_,h⟩
  | step _ _ _ ih => exact ih

theorem recurrent_row (hrec : ∀ i, Reach A i i) (n : Nat) (i : Fin d) :
    ∃ j, 0 < mult (A.pow n) i j := by
  induction n with
  | zero =>
    exact ⟨i,by simp [Mat.pow,Mat.id,mult,unitVec]⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨a,ha⟩ := (hrec j).outgoing
    refine ⟨a.dst,?_⟩
    exact then_pos hj (ha ▸ Nat.zero_lt_of_lt a.copy.isLt)

theorem recurrent_column (hrec : ∀ i, Reach A i i) (n : Nat) (j : Fin d) :
    ∃ i, 0 < mult (A.pow n) i j := by
  induction n with
  | zero =>
    exact ⟨j,by simp [Mat.pow,Mat.id,mult,unitVec]⟩
  | succ n ih =>
    have hturn : (A.pow n).thenM A = A.thenM (A.pow n) :=
      (Mat.ext (funext fun x => A.pow_turn n x)).symm
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := reach_incoming (hrec u)
    exact ⟨v,by change 0 < mult ((A.pow n).thenM A) v j
                rw [hturn]
                exact then_pos hv hu⟩

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite BridgeTransport Components
variable {d e f : Nat} {A : Mat d d} {B : Mat e e}
variable {X : Mat d e} {Y : Mat e f}

/-- A positive product entry has a positive two-factor witness. -/
theorem split_pos {i : Fin d} {j : Fin f} (h : 0 < mult (X.thenM Y) i j) :
    ∃ k, 0 < mult X i k ∧ 0 < mult Y k j := by
  let a : Arrow (X.thenM Y) := ⟨i,j,⟨0,h⟩⟩
  let t := unpack (show X.thenM Y = _ from rfl) a
  have hl : t.left.src = i := (fields rfl a).1
  have hr : t.right.dst = j := (fields rfl a).2
  refine ⟨t.left.dst,?_,?_⟩
  · rw [← hl]
    exact Nat.zero_lt_of_lt t.left.copy.isLt
  · rw [t.ok,← hr]
    exact Nat.zero_lt_of_lt t.right.copy.isLt

theorem positive_power_reach {i j : Fin d} {n : Nat}
    (hn : 0 < n) (h : 0 < mult (A.pow n) i j) : Reach A i j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact .edge h
    | succ n =>
      obtain ⟨k,hk,hj⟩ := split_pos h
      exact (ih (by omega) hk).trans (.edge hj)

/-- Paths represented by powers do not leave a terminal component. -/
theorem terminal_power {C : Component A} (hc : Terminal C) {n : Nat}
    {i j : Fin d} (hi : i ∈ C.members) (h : 0 < mult (A.pow n) i j) :
    j ∈ C.members := by
  cases n with
  | zero =>
    by_cases eq : i = j
    · rwa [←eq]
    · simp [Mat.pow,Mat.id,mult,unitVec,eq] at h
  | succ n => exact hc i hi j (positive_power_reach (by omega) h)

theorem initial_power {C : Component A} (hc : Initial C) {n : Nat}
    {i j : Fin d} (hj : j ∈ C.members) (h : 0 < mult (A.pow n) i j) :
    i ∈ C.members := by
  cases n with
  | zero =>
    by_cases eq : i = j
    · rwa [eq]
    · simp [Mat.pow,Mat.id,mult,unitVec,eq] at h
  | succ n => exact hc j hj i (positive_power_reach (by omega) h)

theorem se_row {W : Mat d e} {V : Mat e d} {m : Nat} (se : SE A B W V m)
    (hrec : ∀ i, Reach A i i) (i : Fin d) : ∃ j, 0 < mult W i j := by
  obtain ⟨u,hu⟩ := recurrent_row hrec m i
  have eq : W.thenM V = A.pow m := Mat.ext (funext se.rs)
  rw [←eq] at hu
  obtain ⟨j,hj,_⟩ := split_pos hu
  exact ⟨j,hj⟩

theorem se_column {W : Mat d e} {V : Mat e d} {m : Nat} (se : SE A B W V m)
    (hrec : ∀ j, Reach B j j) (j : Fin e) : ∃ i, 0 < mult W i j := by
  obtain ⟨u,hu⟩ := recurrent_column hrec m j
  have eq : V.thenM W = B.pow m := Mat.ext (funext se.sr)
  rw [←eq] at hu
  obtain ⟨i,_,hi⟩ := split_pos hu
  exact ⟨i,hi⟩

theorem reverse_se {W : Mat d e} {V : Mat e d} {m : Nat} (se : SE A B W V m) :
    SE B A V W m := ⟨se.backward,se.forward,se.sr,se.rs⟩

theorem product_row {W : Mat d e} (h : Product A B W)
    (hrec : ∀ i, Reach A i i) (i : Fin d) : ∃ j, 0 < mult W i j := by
  obtain ⟨_,_,se⟩ := BridgeProducts.shift_equivalence h
  exact se_row se hrec i

theorem product_column {W : Mat d e} (h : Product A B W)
    (hrec : ∀ j, Reach B j j) (j : Fin e) : ∃ i, 0 < mult W i j := by
  obtain ⟨_,_,se⟩ := BridgeProducts.shift_equivalence h
  exact se_column se hrec j

end SFTDimension.MultiBridgeImage

namespace SFTDimension.MultiBridgeImage
open Bipartite BridgeTransport Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {W : Mat d e} {V : Mat e d} {m : Nat}
variable {C : Component A} {D : Component B}

/-- The diagonal product forces a single common reverse factor to
respect the terminal match, irrespective of how a mask was extracted. -/
theorem reverse_terminal (se : SE A B W V m) (hc : Terminal C)
    (p : Product C.matrix D.matrix
      (BridgeDecompose.block W C.members.get D.members.get))
    {j : Fin e} (hj : j ∈ D.members) {i : Fin d} (hi : 0 < mult V j i) :
    i ∈ C.members := by
  obtain ⟨a,ha⟩ := List.get_of_mem hj
  obtain ⟨b,hb⟩ := product_column p (fun x => D.irreducible.2 x x) a
  rw [BridgeDecompose.block_mult,ha] at hb
  have g := then_pos hb hi
  have eq : W.thenM V = A.pow m := Mat.ext (funext se.rs)
  rw [eq] at g
  exact terminal_power hc (List.get_mem _ b) g

/-- Dual common reverse-factor support at an initial component. -/
theorem reverse_initial (se : SE A B W V m) (_hc : Initial C)
    (p : Product C.matrix D.matrix
      (BridgeDecompose.block W C.members.get D.members.get))
    {i : Fin d} (hi : i ∈ C.members) {j : Fin e} (hj : 0 < mult V j i)
    (hd : Initial D) :
    j ∈ D.members := by
  obtain ⟨a,ha⟩ := List.get_of_mem hi
  obtain ⟨b,hb⟩ := product_row p (fun x => C.irreducible.2 x x) a
  rw [BridgeDecompose.block_mult,ha] at hb
  have g := then_pos hj hb
  have eq : V.thenM W = B.pow m := Mat.ext (funext se.sr)
  rw [eq] at g
  exact initial_power hd (List.get_mem _ b) g

theorem conjugated_power (se : SE A B W V m) (n : Nat) :
    (V.thenM (A.pow n)).thenM W = B.pow (m+n) := by
  apply Mat.ext
  funext x
  change W (A.pow n (V x)) = _
  rw [Dim.commute_pow W se.forward,se.sr,← B.pow_add]

/-- Precedence of any matched initial/terminal pair is exactly
preserved, as soon as the diagonal products and one-way support
constraints have been extracted from the same ambient W. -/
theorem matched_precedes (se : SE A B W V m)
    {C₀ C₁ : Component A} {D₀ D₁ : Component B}
    (c₀ : Initial C₀) (c₁ : Terminal C₁)
    (d₀ : Initial D₀) (_d₁ : Terminal D₁)
    (p₀ : Product C₀.matrix D₀.matrix
      (BridgeDecompose.block W C₀.members.get D₀.members.get))
    (p₁ : Product C₁.matrix D₁.matrix
      (BridgeDecompose.block W C₁.members.get D₁.members.get))
    (carry₀ : ∀ j ∈ D₀.members, ∀ i, 0 < mult W i j → i ∈ C₀.members)
    (carry₁ : ∀ i ∈ C₁.members, ∀ j, 0 < mult W i j → j ∈ D₁.members)
    (ha : ∀ i, Reach A i i) (hb : ∀ j, Reach B j j) :
    C₀.Precedes C₁ ↔ D₀.Precedes D₁ := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := C₀.nonempty
    obtain ⟨j,hj⟩ := C₁.nonempty
    obtain ⟨n,hn,edge⟩ := (h i hi j hj).pow
    obtain ⟨a,ha'⟩ := se_column (reverse_se se) ha i
    obtain ⟨b,hb'⟩ := se_row se ha j
    have aD := reverse_initial se c₀ p₀ hi ha' d₀
    have bD := carry₁ j hj b hb'
    have g := then_pos (then_pos ha' edge) hb'
    rw [conjugated_power se] at g
    exact (Component.precedes_iff aD bD).mpr (positive_power_reach (by omega) g)
  · intro h
    obtain ⟨i,hi⟩ := D₀.nonempty
    obtain ⟨j,hj⟩ := D₁.nonempty
    obtain ⟨n,hn,edge⟩ := (h i hi j hj).pow
    obtain ⟨a,ha'⟩ := se_column se hb i
    obtain ⟨b,hb'⟩ := se_row (reverse_se se) hb j
    have aC := carry₀ i hi a ha'
    have bC := reverse_terminal se c₁ p₁ hj hb'
    have g := then_pos (then_pos ha' edge) hb'
    rw [conjugated_power (reverse_se se)] at g
    exact (Component.precedes_iff aC bC).mpr (positive_power_reach (by omega) g)

end SFTDimension.MultiBridgeImage
