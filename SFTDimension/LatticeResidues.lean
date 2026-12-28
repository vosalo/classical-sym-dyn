import SFTDimension.LocalizedSandwich
import SFTDimension.SignedLattice

/-!
Explicit ordinary residue quotient for a free integer lattice in
arbitrary additive ambient group. The integer basis coordinates are
supplied, and the time action on them is an integral matrix A.
No rational linear algebra or Smith-form oracle is hidden in the
finite quotient construction.
-/
namespace SFTDimension.LatticeResidues
open Lean.Grind BetweenLattices Signed AddCommMonoid AddCommGroup

@[ext] structure Residues (d m : Nat) where
  read : Fin d → Fin m

variable {d m e : Nat}

instance [NeZero m] : IntModule (Residues d m) where
  zero := ⟨fun _ => 0⟩
  add x y := ⟨fun i => x.read i + y.read i⟩
  neg x := ⟨fun i => -x.read i⟩
  sub x y := ⟨fun i => x.read i - y.read i⟩
  add_zero x := by apply Residues.ext; funext i; exact add_zero _
  add_comm x y := by apply Residues.ext; funext i; exact add_comm _ _
  add_assoc x y z := by apply Residues.ext; funext i; exact add_assoc _ _ _
  neg_add_cancel x := by apply Residues.ext; funext i; exact neg_add_cancel _
  sub_eq_add_neg x y := by apply Residues.ext; funext i; exact sub_eq_add_neg _ _
  nsmul := ⟨fun n x => ⟨fun i => n • x.read i⟩⟩
  zsmul := ⟨fun n x => ⟨fun i => n • x.read i⟩⟩
  zero_zsmul x := by apply Residues.ext; funext i; exact IntModule.zero_zsmul _
  one_zsmul x := by apply Residues.ext; funext i; exact IntModule.one_zsmul _
  add_zsmul n k x := by apply Residues.ext; funext i; exact IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul n x := by
    apply Residues.ext; funext i; exact IntModule.zsmul_natCast_eq_nsmul _ _

def asList (x : Residues d m) : List (Fin m) := (List.finRange d).map x.read

theorem asList_inj : Function.Injective (@asList d m) := by
  intro x y he
  apply Residues.ext
  funext i
  have h := congrArg (fun l : List (Fin m) => l[i.val]?) he
  have hi : i.val < (List.finRange d).length := by simp
  simp only [asList,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem_finRange] at h
  exact Option.some.inj h

instance : DecidableEq (Residues d m) := fun x y =>
  if h : asList x = asList y then isTrue (asList_inj h)
  else isFalse (fun e => h (congrArg asList e))

def all (m : Nat) : (d : Nat) → List (Residues d m)
  | 0 => [⟨fun i => Fin.elim0 i⟩]
  | d+1 => (List.finRange m).flatMap (fun x =>
    (all m d).map (fun v => ⟨Fin.cases x v.read⟩))

theorem all_complete (x : Residues d m) : x ∈ all m d := by
  induction d with
  | zero =>
    simp only [all,List.mem_singleton]
    apply Residues.ext; funext i; exact Fin.elim0 i
  | succ d ih =>
    refine List.mem_flatMap.mpr ⟨x.read 0,List.mem_finRange _,?_⟩
    refine List.mem_map.mpr ⟨⟨fun i => x.read i.succ⟩,ih _,?_⟩
    apply Residues.ext
    funext j
    cases j using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ]

theorem all_length (m d : Nat) : (all m d).length = m^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [all,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,List.length_finRange,Nat.pow_succ,Nat.mul_comm]

variable [NeZero m]

def reduce (x : Vec d) : Residues d m := ⟨fun i => (Fin.intCast (n:=m) (x i))⟩
def rep (x : Residues d m) : Vec d := fun i => x.read i

theorem reduce_rep (x : Residues d m) : reduce (rep x) = x := by
  apply Residues.ext; funext i
  change Fin.intCast (n:=m) ((x.read i).val : Int) = _
  unfold Fin.intCast
  simp only [Int.natCast_nonneg,if_pos]
  exact Fin.ofNat_val_eq_self _

theorem reduce_zero : reduce (m:=m) (fun _ : Fin d => 0) = 0 := by
  apply Residues.ext; funext i; exact Ring.intCast_zero (α:=Fin m)

theorem reduce_add (x y : Vec d) :
    reduce (m:=m) (fun i => x i + y i) = reduce x + reduce y := by
  apply Residues.ext; funext i; exact Ring.intCast_add (α:=Fin m) _ _

theorem reduce_neg (x : Vec d) : reduce (m:=m) (fun i => -x i) = -reduce x := by
  apply Residues.ext; funext i; exact Ring.intCast_neg (α:=Fin m) _

theorem reduce_zero_iff (x : Vec d) :
    reduce (m:=m) x = 0 ↔ ∃ y : Vec d, x = fun i => (m:Int)*y i := by
  constructor
  · intro h
    have e (i : Fin d) : Fin.intCast (n:=m) (x i) = 0 := congrArg (fun v : Residues d m => v.read i) h
    refine ⟨fun i => x i / (m:Int),?_⟩
    funext i
    have eq := (IsCharP.intCast_eq_zero_iff m (x i)).mp (e i)
    have z := Int.emod_add_mul_ediv (x i) (m:Int)
    rw [eq,Int.zero_add] at z
    exact z.symm
  · rintro ⟨y,rfl⟩
    apply Residues.ext; funext i
    change Fin.intCast (n:=m) ((m:Int)*y i) = 0
    exact (IsCharP.intCast_eq_zero_iff (α:=Fin m) m _).2 (Int.emod_eq_zero_of_dvd ⟨_,rfl⟩)

/-- Literal matrix reduction acts by the same coefficients on the
finite quotient. This also covers negative coefficients. -/
def modMat (A : ZMat d e) (x : Residues d m) : Residues e m :=
  ⟨fun j => ((List.finRange d).map (fun i =>
    x.read i * (Fin.intCast (n:=m) (A.entry i j)))).sum⟩

theorem modMat_reduce (A : ZMat d e) (x : Vec d) :
    modMat A (reduce (m:=m) x) = reduce (A x) := by
  apply Residues.ext
  funext j
  change ((List.finRange d).map (fun i => (Fin.intCast (n:=m) (x i))*(Fin.intCast (n:=m) (A.entry i j)))).sum =
    Fin.intCast (n:=m) (A x j)
  conv => rhs; rw [←A.expand]
  change _ = Fin.intCast (n:=m) ((List.finRange d).map (fun i => x i*A.entry i j)).sum
  induction List.finRange d with
  | nil => exact Ring.intCast_zero (α:=Fin m).symm
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    calc
      _ = Fin.intCast (n:=m) (x i * A.entry i j) +
          Fin.intCast ((l.map (fun i => x i*A.entry i j)).sum) :=
        congrArg (· + Fin.intCast ((l.map (fun i => x i*A.entry i j)).sum))
          (Ring.intCast_mul (α:=Fin m) _ _).symm
      _ = _ := (Ring.intCast_add (α:=Fin m) _ _).symm

theorem modMat_add (A : ZMat d e) : Additive (modMat (m:=m) A) := by
  intro x y
  rw [←reduce_rep x,←reduce_rep y,←reduce_add,modMat_reduce,modMat_reduce,modMat_reduce]
  rw [←reduce_add]
  exact congrArg reduce (funext (A.add (rep x) (rep y)))


/-- The arithmetic data needed to compute D/mD in a larger ambient
group. Coordinates off the ordinary lattice are arbitrary. -/
structure Based (V : Type) [IntModule V] (d : Nat) where
  basis : Vec d → V
  coord : V → Vec d
  left : ∀ v, coord (basis v) = v
  add : ∀ u v, basis (fun i => u i + v i) = basis u + basis v
  T : V → V
  tlin : Additive T
  A : ZMat d d
  comm : ∀ u, basis (A u) = T (basis u)

/-- Additive span of a finite generating list. -/
inductive Span {V : Type} [IntModule V] (l : List V) : V → Prop where
  | zero : Span l 0
  | gen {x : V} : x ∈ l → Span l x
  | add {x y : V} : Span l x → Span l y → Span l (x+y)
  | neg {x : V} : Span l x → Span l (-x)

namespace Based
variable {V : Type} [IntModule V] (b : Based V d)

def D (x : V) : Prop := ∃ v, b.basis v = x
def p (m : Nat) [NeZero m] (x : V) : Residues d m := reduce (b.coord x)
def F (m : Nat) [NeZero m] (x : V) : Prop := b.D x ∧ b.p m x = 0

theorem basis_inj : Function.Injective b.basis := by
  intro u v e
  have he := congrArg b.coord e
  simpa only [b.left] using he

theorem basis_zero : b.basis (fun _ => 0) = 0 := by
  have h := b.add (fun _ => 0) (fun _ => 0)
  simp only [Int.add_zero] at h
  grind

theorem basis_neg (x : Vec d) : b.basis (fun i => -x i) = -b.basis x := by
  have h := b.add x (fun i => -x i)
  have he : (fun i => x i + -x i) = (fun _ => 0) := by funext i; omega
  rw [he,b.basis_zero] at h
  grind

theorem Dgroup : Subgroup b.D where
  zero := ⟨_,b.basis_zero⟩
  add := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,b.add u v⟩
  neg := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,b.basis_neg _⟩

theorem p_basis (m : Nat) [NeZero m] (v : Vec d) :
    b.p m (b.basis v) = reduce v := by rw [p,b.left]

theorem p_zero : b.p m 0 = 0 := by rw [←b.basis_zero,b.p_basis,reduce_zero]

theorem p_add {x y : V} (hx : b.D x) (hy : b.D y) :
    b.p m (x+y) = b.p m x + b.p m y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [←b.add,b.p_basis,b.p_basis,b.p_basis,reduce_add]

theorem p_neg {x : V} (hx : b.D x) :
    b.p m (-x) = -b.p m x := by
  obtain ⟨v,rfl⟩ := hx
  rw [←b.basis_neg,b.p_basis,b.p_basis,reduce_neg]

theorem Fgroup : Subgroup (b.F m) where
  zero := ⟨b.Dgroup.zero,b.p_zero⟩
  add := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨b.Dgroup.add hx hy,by rw [b.p_add hx hy,ex,ey,add_zero]⟩
  neg := by
    rintro x ⟨hx,ex⟩
    exact ⟨b.Dgroup.neg hx,by rw [b.p_neg hx,ex]; grind⟩

theorem Flower : Included (b.F m) b.D := fun _ h => h.1

theorem Dstable : Stable b.T b.D := by
  rintro _ ⟨v,rfl⟩
  exact ⟨b.A v,b.comm v⟩

theorem p_comm {x : V} (hx : b.D x) :
    b.p m (b.T x) = modMat b.A (b.p m x) := by
  obtain ⟨v,rfl⟩ := hx
  rw [←b.comm,b.p_basis,b.p_basis,modMat_reduce]

theorem Fstable : Stable b.T (b.F m) := by
  intro x hx
  exact ⟨b.Dstable hx.1,by
    rw [b.p_comm hx.1,hx.2,(modMat_add b.A).zero]⟩

/-- Kernel is literally mD (not a saturation). -/
theorem F_exact (x : V) : b.F m x ↔ ∃ z : Vec d, b.basis (fun i => (m:Int)*z i) = x := by
  constructor
  · rintro ⟨⟨v,rfl⟩,hp⟩
    rw [b.p_basis] at hp
    obtain ⟨w,rfl⟩ := (reduce_zero_iff v).1 hp
    exact ⟨w,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_,rfl⟩,by rw [b.p_basis]; exact (reduce_zero_iff _).2 ⟨z,rfl⟩⟩

/-- Actual ordinary quotient data for any given basis and time,
with no quotient/group axioms supplied for the residues. -/
def quotientData : LocalizedSandwich.Data V (Residues d m) where
  D := b.D
  F := b.F m
  T := b.T
  time := modMat b.A
  p := b.p m
  elems := all m d
  complete := all_complete
  dgroup := b.Dgroup
  fgroup := b.Fgroup
  lower := b.Flower
  dstable := b.Dstable
  fstable := b.Fstable
  tlin := b.tlin
  timelin := modMat_add b.A
  add := fun _ _ => b.p_add
  eq0 := fun _ h => ⟨fun e => ⟨h,e⟩, And.right⟩
  onto := fun q => ⟨b.basis (rep q),⟨_,rfl⟩,by rw [b.p_basis,reduce_rep]⟩
  commute := fun _ => b.p_comm

/-- Explicit bound on the number of subgroup candidates, rather
than an abstract finite-index argument. -/
theorem candidate_bound :
    (b.quotientData (m:=m)).candidates.length ≤ 2^(m^d) := by
  have h := (b.quotientData (m:=m)).candidates_bound
  change _ ≤ 2^(all m d).length at h
  rwa [all_length] at h

theorem candidate_complete {M : V → Prop}
    (h : (b.quotientData (m:=m)).Sandwich M) :
    ∃ s ∈ (b.quotientData (m:=m)).candidates,
     (b.quotientData (m:=m)).lift (fun q => q ∈ s) = M :=
  (b.quotientData (m:=m)).candidates_complete h

/-- Basis and additive maps commute with ordinary natural multiples. -/
theorem basis_scale (k : Nat) (v : Vec d) :
    b.basis (fun i => (k:Int)*v i) = (k:Int) • b.basis v := by
  induction k with
  | zero =>
    simp only [Int.natCast_zero,Int.zero_mul,b.basis_zero,IntModule.zero_zsmul]
  | succ k ih =>
    rw [Int.natCast_succ]
    have eq : (fun i => ((k:Int)+1)*v i) = fun i => (k:Int)*v i+v i := by
      funext i; rw [Int.add_mul,Int.one_mul]
    rw [eq,b.add,ih,IntModule.add_zsmul,IntModule.one_zsmul]

theorem additive_scale {W : Type} [IntModule W] {f : V → W}
    (h : Additive f) (k : Nat) (v : V) :
    f ((k:Int) • v) = (k:Int) • f v := by
  induction k with
  | zero => simp only [Int.natCast_zero,IntModule.zero_zsmul,h.zero]
  | succ k ih => rw [Int.natCast_succ,IntModule.add_zsmul,h,ih,
    IntModule.add_zsmul,IntModule.one_zsmul,IntModule.one_zsmul]

theorem F_scaled (x : V) : b.F m x ↔ ∃ z, b.D z ∧ (m:Int) • z = x := by
  rw [b.F_exact]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨b.basis v,⟨_,rfl⟩,(b.basis_scale _ _).symm⟩
  · rintro ⟨z,⟨v,rfl⟩,rfl⟩
    exact ⟨v,b.basis_scale _ _⟩

/-- Inverting invertible time commutes with the literal lower
lattice mD. This ties the ordinary quotient enumeration to the
sandwich m L ⊆ M ⊆ L in the arithmetic proof. -/
theorem localized_F_scaled (inj : Function.Injective b.T)
    (surj : Function.Surjective b.T) (x : V) :
    localized b.T (b.F m) x ↔
      ∃ z, localized b.T b.D z ∧ (m:Int) • z = x := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨v,hv,eq⟩ := (b.F_scaled _).1 hk
    obtain ⟨z,ez⟩ := TopLocalization.iter_surjective surj k v
    refine ⟨z,⟨k,by rw [ez]; exact hv⟩,?_⟩
    apply TopLocalization.iter_injective inj k
    rw [additive_scale (b.tlin.power k),ez,eq]
  · rintro ⟨z,⟨k,hk⟩,rfl⟩
    exact ⟨k,(b.F_scaled _).2 ⟨iter b.T k z,hk,
      (additive_scale (b.tlin.power k) m z).symm⟩⟩

/-- Enumeration of every time-biinvariant subgroup of the
localized m-sandwich. The ordinary lattice basis input is the
only coordinate data required. -/
theorem localized_candidate_complete (inj : Function.Injective b.T)
    (surj : Function.Surjective b.T) (M : V → Prop)
    (group : Subgroup M)
    (lower : ∀ x, (∃ z, localized b.T b.D z ∧ (m:Int) • z = x) → M x)
    (upper : Included M (localized b.T b.D))
    (time : ∀ x, M (b.T x) ↔ M x) :
    ∃ s ∈ (b.quotientData (m:=m)).candidates,
     (b.quotientData (m:=m)).lift (fun q => q ∈ s) = M :=
  b.candidate_complete ⟨group,fun _ h => lower _ ((b.localized_F_scaled inj surj _).1 h),upper,time⟩

/-- Recover an explicit finite ordinary generating list from a
finite-image subgroup. In coordinates, retain each residue whose
stable-image code lies in the list, and adjoin the scaled basis. -/
def ordinaryGens (s : List (Residues d m)) : List V :=
  ((List.finRange d).map (fun i => b.basis (fun j => (m:Int)*unitVec i j))) ++
  (((all m d).filter (fun q =>
      s.contains (iter (modMat b.A) (all m d).length q))).map (fun q => b.basis (rep q)))

theorem gens_length (s : List (Residues d m)) :
    (b.ordinaryGens s).length ≤ d+m^d := by
  simp only [ordinaryGens,List.length_append,List.length_map,List.length_finRange]
  apply Nat.add_le_add_left
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [all_length]; exact Nat.le_refl _)

theorem scaled_span (s : List (Residues d m)) (v : Vec d) :
    Span (b.ordinaryGens s) (b.basis (fun j => (m:Int)*v j)) := by
  apply vec_ind (P := fun x => Span (b.ordinaryGens s) (b.basis (fun j => (m:Int)*x j))) _ _ _ _ v
  · simp only [Int.mul_zero,b.basis_zero]
    exact .zero
  · intro i
    exact .gen (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))
  · intro x y hx hy
    simp only [Int.mul_add,b.add]; exact .add hx hy
  · intro x hx
    simp only [Int.mul_neg,b.basis_neg]; exact .neg hx

theorem gen_valid (s : List (Residues d m))
    (h : (b.quotientData (m:=m)).Valid (fun q => q ∈ s))
    {x : V} (hx : x ∈ b.ordinaryGens s) :
    b.D x ∧ (b.quotientData (m:=m)).lift (fun q => q ∈ s) x := by
  let d0 := b.quotientData (m:=m)
  obtain hl|hr := List.mem_append.mp hx
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    have e : b.F m (b.basis (fun j => (m:Int)*unitVec i j)) :=
      (b.F_exact _).2 ⟨_,rfl⟩
    exact ⟨e.1,(d0.lift_sandwich h).lower ⟨0,e⟩⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    refine ⟨⟨_,rfl⟩,⟨0,⟨_,rfl⟩,?_⟩⟩
    have e := List.contains_iff_mem.mp (List.mem_filter.mp hq).2
    change iter (modMat b.A) (all m d).length (b.p m (b.basis (rep q))) ∈ s
    rw [b.p_basis,reduce_rep]; exact e

/-- The generating list spans the exact ordinary intersection.
In particular, testing subgroup candidates need not leave an
abstract existential predicate on a rational ambient module. -/
theorem ordinary_span (s : List (Residues d m))
    (h : (b.quotientData (m:=m)).Valid (fun q => q ∈ s)) (x : V) :
    Span (b.ordinaryGens s) x ↔
      b.D x ∧ (b.quotientData (m:=m)).lift (fun q => q ∈ s) x := by
  let d0 := b.quotientData (m:=m)
  let m0 := d0.lift_sandwich h
  constructor
  · intro hx
    induction hx with
    | zero => exact ⟨b.Dgroup.zero,m0.group.zero⟩
    | gen hg => exact b.gen_valid s h hg
    | add _ _ h1 h2 => exact ⟨b.Dgroup.add h1.1 h2.1,m0.group.add h1.2 h2.2⟩
    | neg _ h1 => exact ⟨b.Dgroup.neg h1.1,m0.group.neg h1.2⟩
  · rintro ⟨⟨v,rfl⟩,hv⟩
    let q : Residues d m := reduce v
    have hd : d0.D (b.basis v) := ⟨_,rfl⟩
    have hs := (d0.lift_stage (k:=0) h hd).1 hv
    change iter (modMat b.A) (all m d).length (b.p m (b.basis v)) ∈ s at hs
    rw [b.p_basis] at hs
    have hg : b.basis (rep q) ∈ b.ordinaryGens s := by
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q,List.mem_filter.mpr
        ⟨all_complete _,List.contains_iff_mem.mpr hs⟩,rfl⟩))
    let diff := fun i => v i + -(rep q i)
    have hz : reduce (m:=m) diff = 0 := by
      unfold diff
      rw [reduce_add,reduce_neg,reduce_rep]
      change q + -q = 0; grind
    obtain ⟨w,ew⟩ := (reduce_zero_iff diff).1 hz
    have hdif : v = fun j => rep q j+(m:Int)*w j := by
      funext i
      have e := congrFun ew i
      change v i + -(rep q i) = (m:Int)*w i at e
      omega
    exact hdif.symm ▸ (show Span (b.ordinaryGens s) (b.basis (fun j => rep q j+(m:Int)*w j)) by
      rw [b.add]; exact .add (.gen hg) (b.scaled_span s w))

/-- Localizing the explicit ordinary span recovers the lifted
subgroup exactly. -/
theorem localized_span (s : List (Residues d m))
    (h : (b.quotientData (m:=m)).Valid (fun q => q ∈ s)) :
    localized b.T (Span (b.ordinaryGens s)) =
      (b.quotientData (m:=m)).lift (fun q => q ∈ s) := by
  funext x; apply propext
  let d0 := b.quotientData (m:=m)
  let m0 := d0.lift_sandwich h
  constructor
  · rintro ⟨k,hk⟩
    exact (d0.sandwich_time m0 x k).1 ((b.ordinary_span s h _).1 hk).2
  · intro hx
    obtain ⟨k,hk⟩ := m0.upper hx
    exact ⟨k,(b.ordinary_span s h _).2 ⟨hk,(d0.sandwich_time m0 x k).2 hx⟩⟩

end Based
end SFTDimension.LatticeResidues
