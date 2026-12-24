import SFTDimension.Hub

/-!
Computing first returns by matrix multiplication. After the first arrow
we suppress all departures from the marked vertex. The packed arrows
of this product are in bijection with words avoiding the marked vertex
at every intermediate time. This works with arbitrary multiplicities.
-/

namespace SFTDimension.Hub
open Bipartite OrbitCount
variable {d n : Nat} {A : Mat d d} {H : Hub A}

/-- Suppress departures from the hub (but still allow arrival). -/
def stop (H : Hub A) : Mat d d :=
  Mat.fromRows (fun i j => if i = H.vertex then 0 else A (unitVec i) j)
    (fun i j => by
      dsimp only
      split
      · exact Int.le_refl _
      · exact A.pos _ (by intro k; unfold unitVec; split <;> simp) j)

theorem mult_stop (H : Hub A) (i j : Fin d) :
    mult H.stop i j = if i = H.vertex then 0 else mult A i j := by
  unfold stop mult
  rw [Mat.fromRows_unit]
  split <;> rfl

def product (H : Hub A) : Nat → Mat d d
  | 0 => A
  | n+1 => (H.product n).thenM H.stop

theorem product_eq (H : Hub A) (n : Nat) :
    H.product n = A.thenM (H.stop.pow n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [product,ih]; rfl

namespace Packed

theorem away (e : Arrow H.stop) : e.src ≠ H.vertex := by
  intro eq
  have ht := Nat.zero_lt_of_lt e.copy.isLt
  rw [mult_stop,if_pos eq] at ht
  omega

def forget (e : Arrow H.stop) : Arrow A :=
  ⟨e.src,e.dst,⟨e.copy.val,by
    have ht := e.copy.isLt
    have h := H.mult_stop e.src e.dst
    rw [if_neg (away e)] at h
    omega⟩⟩

def restrict (e : Arrow A) (h : e.src ≠ H.vertex) : Arrow H.stop :=
  ⟨e.src,e.dst,⟨e.copy.val,by rw [mult_stop,if_neg h]; exact e.copy.isLt⟩⟩

theorem forget_restrict (e : Arrow A) (h : e.src ≠ H.vertex) :
    forget (restrict (H := H) e h) = e := rfl

theorem forget_inj : Function.Injective (forget (H := H)) := by
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩ eq
  have es : a = i := congrArg Arrow.src eq
  have et : b = j := congrArg Arrow.dst eq
  subst i; subst j
  have ec : c = k := Fin.ext (congrArg (fun e => e.copy.val) eq)
  rw [ec]

def splitLast (e : Arrow (H.product (n+1))) : Tile (H.product n) H.stop :=
  unpack (show (H.product n).thenM H.stop = H.product (n+1) from rfl) e

def symbol (H : Hub A) : (n : Nat) → Arrow (H.product n) → Nat → Arrow A
  | 0, e, _ => e
  | n+1, e, i =>
    if i = n+1 then forget (splitLast e).right else symbol H n (splitLast e).left i

theorem left_src (e : Arrow (H.product (n+1))) : (splitLast e).left.src = e.src :=
  (fields (show (H.product n).thenM H.stop = H.product (n+1) from rfl) e).1

theorem right_dst (e : Arrow (H.product (n+1))) : (splitLast e).right.dst = e.dst :=
  (fields (show (H.product n).thenM H.stop = H.product (n+1) from rfl) e).2

theorem first (e : Arrow (H.product n)) : (symbol H n e 0).src = e.src := by
  induction n with
  | zero => rfl
  | succ n ih => rw [symbol,if_neg (by omega),ih,left_src]

theorem last (e : Arrow (H.product n)) : (symbol H n e n).dst = e.dst := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [symbol,if_pos rfl]
    exact right_dst e

def Valid (H : Hub A) (n : Nat) (w : Nat → Arrow A) :=
  ∀ i, i < n → (w i).dst = (w (i+1)).src ∧ (w (i+1)).src ≠ H.vertex

theorem valid (e : Arrow (H.product n)) : Valid H n (symbol H n e) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases h : i = n
    · subst i
      rw [symbol,if_neg (by omega),symbol,if_pos rfl,last]
      exact ⟨(splitLast e).ok,away (splitLast e).right⟩
    · rw [symbol,if_neg (by omega),symbol,if_neg (by omega)]
      exact ih _ i (by omega)

theorem ext {e f : Arrow (H.product n)}
    (eq : ∀ i, i ≤ n → symbol H n e i = symbol H n f i) : e = f := by
  induction n with
  | zero => exact eq 0 (by omega)
  | succ n ih =>
    have l : (splitLast e).left = (splitLast f).left := by
      apply ih
      intro i hi
      have h := eq i (by omega)
      rwa [symbol,if_neg (by omega),symbol,if_neg (by omega)] at h
    have r : (splitLast e).right = (splitLast f).right := by
      apply forget_inj
      have h := eq (n+1) (by omega)
      rwa [symbol,if_pos rfl,symbol,if_pos rfl] at h
    have he : splitLast e = splitLast f := by
      generalize splitLast e = x at *
      generalize splitLast f = y at *
      cases x; cases y
      simp only at l r
      subst_vars
      rfl
    have eqp := congrArg (pack (show (H.product n).thenM H.stop = H.product (n+1) from rfl)) he
    simpa only [splitLast,pack_unpack] using eqp

theorem exists_packed (w : Nat → Arrow A) (hw : Valid H n w) :
    ∃ e : Arrow (H.product n), ∀ i, i ≤ n → symbol H n e i = w i := by
  induction n with
  | zero =>
    exact ⟨w 0,fun i hi => by rw [show i=0 by omega]; rfl⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih (fun i hi => hw i (by omega))
    let a := restrict (H := H) (w (n+1)) (hw n (by omega)).2
    let t : Tile (H.product n) H.stop := ⟨e,a,by
      rw [←last e,he n (by omega)]
      exact (hw n (by omega)).1⟩
    refine ⟨pack (show (H.product n).thenM H.stop = H.product (n+1) from rfl) t,?_⟩
    intro i hi
    rw [symbol]
    simp only [splitLast,unpack_pack]
    split
    next eq => subst i; rfl
    next => exact he _ (by omega)

def based (H : Hub A) (n : Nat) (k : Fin (mult (H.product n) H.vertex H.vertex)) :
    Arrow (H.product n) := ⟨H.vertex,H.vertex,k⟩

theorem closed (k : Fin (mult (H.product n) H.vertex H.vertex)) :
    Closed (n+1) (symbol H n (based H n k)) := by
  refine ⟨by omega,fun i => ?_⟩
  by_cases h : i.val = n
  · rw [h,Nat.mod_self,last,first]; rfl
  · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)]
    exact (valid _ i.val (by omega)).1

def repeated (H : Hub A) (n : Nat) (k : Fin (mult (H.product n) H.vertex H.vertex)) :=
  (loop (closed (H := H) (n := n) k)).repeatPoint (by omega)

theorem read (k : Fin (mult (H.product n) H.vertex H.vertex)) (i : Nat) (hi : i ≤ n) :
    (repeated H n k).word i = symbol H n (based H n k) i := by
  unfold repeated
  rw [PeriodBound.Walk.symbol _ _ _ (by omega)]
  change symbol H n _ (i % (n+1)) = _
  rw [Nat.mod_eq_of_lt (by omega : i < n+1)]

def decode (H : Hub A) (n : Nat) (k : Fin (mult (H.product n) H.vertex H.vertex)) :
    H.Return (n+1) := by
  refine ⟨repeated H n k,by omega,PeriodBound.Walk.shift_repeat _ _,?_,?_⟩
  · have eq := read k 0 (Nat.zero_le n)
    simp only [Int.natCast_zero] at eq
    rw [Hit,eq,first]; rfl
  · intro j hj
    rw [Hit,read k _ (by omega)]
    have h := (valid (based H n k) (j.val-1) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] at h

theorem decode_inj (H : Hub A) (n : Nat) : Function.Injective (decode H n) := by
  intro i j eq
  have he : based H n i = based H n j := by
    apply Packed.ext
    intro k hk
    rw [←read _ _ hk,←read _ _ hk]
    exact congrArg (fun u : H.Return (n+1) => u.val.word k) eq
  exact Fin.ext (congrArg (fun a => a.copy.val) he)

theorem decode_surj (H : Hub A) (n : Nat) : Function.Surjective (decode H n) := by
  intro u
  let w := fun i : Nat => u.val.word i
  have hw : Valid H n w := by
    intro i hi
    refine ⟨?_,u.property.2.2.2 ⟨i+1,by omega⟩ (by simp)⟩
    simp only [w,Int.natCast_succ,u.val.next]
  obtain ⟨e,he⟩ := exists_packed w hw
  have es : e.src = H.vertex := by
    rw [←first e,he _ (by omega)]
    exact u.property.2.2.1
  have et : e.dst = H.vertex := by
    rw [←last e,he _ (by omega)]
    unfold w
    rw [u.val.next]
    simpa only [Hit,Int.zero_add,Int.natCast_succ] using u.property.gap.last
  obtain ⟨a,b,k⟩ := e
  change a = H.vertex at es
  change b = H.vertex at et
  subst a b
  refine ⟨k,Subtype.ext (window_eq (by omega : 0 < n+1)
    (decode H n k).property.2.1 u.property.2.1 ?_)⟩
  intro i
  exact (read k i.val (by omega)).trans (he _ (by omega))

end Packed

theorem count_product (H : Hub A) (n : Nat) :
    H.count (n+1) = mult (H.product n) H.vertex H.vertex := by
  let m := mult (H.product n) H.vertex H.vertex
  let xs := (List.finRange m).map (Packed.decode H n)
  have dn : xs.Nodup := by
    apply List.pairwise_map.mpr
    have nd : (List.finRange m).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_iff_getElem]
      simp
      intros
      omega
    exact nd.imp (fun ne eq => ne (Packed.decode_inj H n eq))
  have perm : (H.returns (n+1)).Perm xs := by
    apply List.perm_iff_count.mpr
    intro u
    obtain ⟨k,hk⟩ := Packed.decode_surj H n u
    have hx : u ∈ xs := List.mem_map.mpr ⟨k,List.mem_finRange _,hk⟩
    simp [(H.distinct_returns _).count,dn.count,hx,mem_returns]
  simpa only [count,xs,List.length_map,List.length_finRange,m] using perm.length_eq

theorem count_one (H : Hub A) : H.count 1 = mult A H.vertex H.vertex := H.count_product 0

/-- Exact first-return formula: first take an arbitrary edge, then use
only edges whose source is outside the hub. -/
theorem count_power (H : Hub A) (n : Nat) :
    H.count (n+1) = mult (A.thenM (H.stop.pow n)) H.vertex H.vertex := by
  rw [H.count_product,H.product_eq]

end SFTDimension.Hub
