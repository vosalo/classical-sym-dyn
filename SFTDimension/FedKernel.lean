import SFTDimension.ClockFinal

/-! The integral fibre of the identity in the projective comparison.
Every signed numerator in this fibre can be padded to a positive datum
in the same fibre. Its dimension action has a time-one realization.
No inverse numerator or dimension automorphism is required as input. -/
namespace SFTDimension.ClockTrace.Summand
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
open OrderGraph.CornerCoordinateEvaluation CornerLift TerminalReadout JointSigned
variable {n d : Nat} {C : ZMat n n} {A : ZMat d d}
variable (D : Summand C A)
local notation "M" => End.integralMap C

theorem raw_corner (R : ZMat d d) (f : ∀ x,R (A x)=A (R x)) :
    Corner D.obj D.obj (D.incl D R f) := by
  constructor
  · apply Subtype.ext
    change End.integralMap _*End.integralMap _=End.integralMap _
    rw [←End.integral_comp]; apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change D.inc (D.get (D.inc (R (D.get x))))=_
    rw [D.retract]; rfl
  · apply Subtype.ext
    change End.integralMap _*End.integralMap _=End.integralMap _
    rw [←End.integral_comp]; apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change D.inc (R (D.get (D.inc (D.get x))))=_
    rw [D.retract]; rfl

theorem kernel_inverse {k : Nat} (R : ZMat d d) (f : ∀ x,R (A x)=A (R x))
    (h : proj M (D.incl D R f)=time M^k*D.ideal.e) :
    ∃ (l : Nat) (S : ZMat d d), IntegralSE A A R S (k+l) := by
  have b : proj M D.obj=time M^0*D.ideal.e := by rw [pow_zero,one_mul]; rfl
  have e : D.ideal.e*D.ideal.e=proj M D.obj := D.ideal.idem
  have nl := delayed_error h b e
  have nr := delayed_error b h e
  rw [Nat.zero_add] at nr
  have cen (a : Algebra M) := move_power _ a (central M a) (k+1)
  have ht : (rawOrder M).mem (clock M) := ⟨C,rfl⟩
  have hc (i : Nat) : (rawOrder M).mem (clock M^i) := by
    induction i with
    | zero => rw [pow_zero]; exact (rawOrder M).one
    | succ i ih => rw [pow_succ]; exact (rawOrder M).mul ih ht
  have back : Corner D.obj D.obj (clock M*D.obj) :=
    ⟨by rw [←mul_assoc,←central,mul_assoc,D.idem],by rw [mul_assoc,D.idem]⟩
  rw [←mul_assoc (clock M) D.obj _] at nl
  rw [←mul_assoc (clock M) (D.incl D R f) _,central,mul_assoc] at nr
  obtain ⟨m,z,hm,oz,le,ri⟩ := exact_powers (rawOrder M) cen D.idem D.idem (D.raw_corner R f)
    back (hc _) D.ord ⟨_,rfl⟩ ((rawOrder M).mul ht D.ord) nl nr
  rw [←power_mul] at le ri
  have bound : k ≤ (k+1)*m :=
    Nat.le_trans (by omega : k ≤ k+1) (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨Y,hY⟩ := oz
  change End.integralMap Y=z.val at hY
  have hx : End.integralMap (D.block D R)=(D.incl D R f).val := rfl
  refine ⟨(k+1)*m-k,D.takeBlock D Y,?_⟩
  rw [Nat.add_sub_of_le bound]
  refine ⟨f,D.extract D (by rw [hY]; exact z.property),?_,?_⟩
  · intro x
    have t := D.prod_act hx hY le (D.inc x)
    rw [block_act,D.retract,D.output] at t
    rw [take_act,t,D.retract]
  · intro x
    have t := D.prod_act hY hx ri (D.inc x)
    rw [block_act,D.retract,D.output] at t
    exact (D.retract _).symm.trans ((congrArg D.get.act t).trans (D.retract _))


variable {X : Mat d d} (P : Summand C (integral X))

theorem fibre_positive (px : Primitive X) {k : Nat}
    (R : ZMat d d) (f : ∀ x,R (X x)=X (R x))
    (h : proj M (P.incl P R f)=time M^k*P.ideal.e) :
    ∃ (s : Data X X) (a b : Nat), P.observe P (Transport.ofData s)=P.ideal.e ∧
      a+k=b+s.k ∧ ∀ x, X.pow a (R x) = X.pow b (s.P x) := by
  obtain ⟨l,S,hse⟩ := P.kernel_inverse R f h
  let u : Transport (integral X) (integral X) := ⟨R,S,k,l,hse⟩
  have e : P.observe P u=P.ideal.e := by
    apply cancel_time M k
    exact (undo M k _).trans h
  rcases u.dichotomy px px with pos | neg
  · obtain ⟨s,a,b,kb,eq⟩ := pos.data
    refine ⟨s,a,b,(P.aligned P (u:=u) (v:=Transport.ofData s) ⟨a,b,kb,eq⟩).symm.trans e,kb,?_⟩
    intro x
    have t := eq x
    rw [ZMat.iter_integral,ZMat.iter_integral] at t
    exact t
  · obtain ⟨s,w⟩ := neg.data
    exfalso
    apply P.exclude_minus px s
    rw [←P.aligned P w,P.observe_opp,e]

theorem fibre_product (px : Primitive X) {k : Nat}
    (R : ZMat d d) (f : ∀ x,R (X x)=X (R x))
    (h : proj M (P.incl P R f)=time M^k*P.ideal.e) :
    ∃ t, ∀ m ≥ t, ∃ U : Mat d d, Product X X U ∧ ∀ x, U x = X.pow m (R x) := by
  obtain ⟨s,a,b,e,_,eq⟩ := P.fibre_positive px R f h
  have comp := (P.loop_unipotent px s (.inl e)).compatible
  have path := (PreparedActualExistence.realizes_iff_path s.iso).mp
    ((ExactRange.canonical_range px px s.iso).mpr comp)
  have rep : Represents s.iso.act s.P s.k := map_rep _ s.h.forward _
  obtain ⟨t,up⟩ := (path_iff_eventual rep).mp path
  refine ⟨a+t,fun m hm => ⟨_,up (b+(m-a)) (by omega),?_⟩⟩
  intro x
  change X.pow (b+(m-a)) (s.P x) = _
  rw [Mat.pow_add,←eq,←Mat.pow_add,Nat.add_sub_of_le (by omega : a ≤ m)]


def Radical (J : ZMat d d) : Prop :=
  ∃ f : ∀ x,J (A x)=A (J x), invisible M (D.incl D J f)

theorem radical_iff {k : Nat} {R J : ZMat d d} (f : ∀ x,R (A x)=A (R x))
    (eq : ∀ x i, R x i = A.iter k x i + J x i) :
    D.Radical J ↔ proj M (D.incl D R f)=time M^k*D.ideal.e := by
  have jf : ∀ x,J (A x)=A (J x) := by
    intro x
    have g := f x
    rw [show R x = _ from funext (eq x),funext (A.add _ _),
      show R (A x) = _ from funext (eq _),ZMat.turn] at g
    exact funext fun i=>Int.add_left_cancel (congrFun g i)
  have e : D.incl D R f-clock M^k*D.obj=D.incl D J jf := by
    apply Subtype.ext
    change End.integralMap (D.block D R)-(clock M^k).val*End.integralMap (D.block D _) =
      End.integralMap (D.block D J)
    rw [pow_val,←End.integral_power,←End.integral_comp]
    apply End.eq_basis
    intro i j
    change (End.integralMap (D.block D R)).entry i j + (-1:Rat)*(End.integralMap _).entry i j = _
    rw [End.integral_entry,End.integral_entry,End.integral_entry]
    change (D.inc (R (D.get (unitVec i))) j:Rat) +
      (-1:Rat)*(C.iter k (D.inc (D.get (unitVec i))) j:Rat) = (D.inc (J (D.get (unitVec i))) j:Rat)
    rw [D.output,funext (eq (D.get (unitVec i))),D.inc.add,Rat.intCast_add]
    grind
  rw [←D.proj_power,project_eq,e]
  exact ⟨fun ⟨_,h⟩=>h, fun h=>⟨jf,h⟩⟩

def perturb (A : ZMat d d) (k : Nat) (J : ZMat d d) : ZMat d d where
  act x i := A.iter k x i + J x i
  add x y i := by rw [ZMat.add,ZMat.add]; omega

theorem perturb_commutes {J : ZMat d d} (k : Nat) (h : D.Radical J) :
    ∀ x, perturb A k J (A x)=A (perturb A k J x) := by
  intro x
  obtain ⟨f,_⟩ := h
  simp only [perturb,ZMat.turn,f,funext (A.add _ _)]

theorem kernel_iff (px : Primitive X) (s : Data X X) :
    Aff (P.readData P s).pair.x P.ideal.e ↔
      ∃ J : ZMat d d, P.Radical J ∧ ∀ x i, s.P x i = X.pow s.k x i + J x i := by
  have e : P.observe P (Transport.ofData s)=P.ideal.e ↔
      proj M (P.incl P (integral s.P) (of_positive s.h).forward)=time M^s.k*P.ideal.e := by
    have t : time M^s.k * P.observe P (Transport.ofData s) =
        proj M (P.incl P (integral s.P) (of_positive s.h).forward) := undo M _ _
    rw [←t]
    exact ⟨congrArg (fun z=>time M^s.k*z),fun a=>cancel_time M _ a⟩
  have aux {J : ZMat d d} (eq : ∀ x i, s.P x i = X.pow s.k x i + J x i) :
      P.Radical J ↔ P.observe P (Transport.ofData s)=P.ideal.e := by
    rw [e]
    exact P.radical_iff (k:=s.k) (of_positive s.h).forward (by rw [ZMat.iter_integral]; exact eq)
  constructor
  · intro h
    let J : ZMat d d := ⟨fun x i=>s.P x i-X.pow s.k x i,by
      intro x y i
      simp only [Mat.add]; omega⟩
    have t : ∀ x i, s.P x i = X.pow s.k x i + J x i := by
      intro x i; change _ = _ + (_ - _); omega
    exact ⟨J,(aux t).mpr (h.resolve_right (P.exclude_minus px s)),t⟩
  · rintro ⟨J,p,t⟩
    exact .inl ((aux t).mp p)


theorem radical_realization (px : Primitive X) {J : ZMat d d} (h : P.Radical J) (k : Nat) :
    (∃ (s : Data X X) (a b : Nat), P.observe P (Transport.ofData s)=P.ideal.e ∧
      (∀ i, 0<i → chi s.iso i = 0) ∧
      (∃ F : BlockIso X X, PlaqueAction.canonical F=s.iso.act) ∧
      a+k=b+s.k ∧ ∀ x, X.pow a (fun i=>X.pow k x i + J x i) = X.pow b (s.P x)) ∧
    ∃ t, ∀ m ≥ t, ∃ U : Mat d d, Product X X U ∧
      ∀ x, U x = X.pow m (fun i=>X.pow k x i + J x i) := by
  let R := perturb (integral X) k J
  have f : ∀ x,R (X x)=X (R x) := P.perturb_commutes k h
  have p := (P.radical_iff (k:=k) (J:=J) f (fun _ _ => rfl)).mp h
  obtain ⟨s,a,b,e,ue,eq⟩ := P.fibre_positive px R f p
  have unip := P.loop_unipotent px s (.inl e)
  have reduce (x) : R x = fun i=>X.pow k x i + J x i := by
    change (fun i=>(integral X).iter k x i+J x i) = _
    rw [ZMat.iter_integral]; rfl
  simp only [← reduce]
  exact ⟨⟨s,a,b,e,fun _ hi=>chi_unipotent unip hi,
    (ExactRange.canonical_range px px _).mpr unip.compatible,ue,eq⟩,
    P.fibre_product px R f p⟩


open FreeCoordinateElimination FreeCoordinateElimination.MatrixRows
open OrderGraph.Normalization (plus scale)

private theorem separate {r : Nat} {xs : List (VecQ r)} {x v : VecQ r}
    (h : ZSpan (v::xs) x) :
    ∃ (a : Int) (y : VecQ r), ZSpan xs y ∧ x = plus (scale (a:Rat) v) y := by
  induction h with
  | zero =>
    exact ⟨0,_,.zero,by funext i; simp [plus,scale,OrderGraph.Normalization.zero]; grind⟩
  | gen g hg =>
    rcases List.mem_cons.mp hg with rfl | m
    · exact ⟨1,_,.zero,by funext i; simp [plus,scale,OrderGraph.Normalization.zero]; grind⟩
    · exact ⟨0,_,.gen g m,by funext i; simp [plus,scale]; grind⟩
  | add _ _ h g =>
    obtain ⟨a,y,p,rfl⟩ := h
    obtain ⟨b,z,t,rfl⟩ := g
    refine ⟨a+b,_,.add p t,?_⟩
    funext i; simp only [scale,plus,Rat.intCast_add]; grind
  | times a _ h =>
    obtain ⟨b,y,p,rfl⟩ := h
    refine ⟨a*b,_,.times a p,?_⟩
    funext i; simp only [scale,plus,Rat.intCast_mul]; grind

private theorem extendSpan {r : Nat} {xs : List (VecQ r)} {x : VecQ r} (v : VecQ r)
    (h : ZSpan xs x) : ZSpan (v::xs) x := by
  induction h with
  | zero => exact .zero
  | gen g m => exact .gen g (List.mem_cons_of_mem _ m)
  | add _ _ p q => exact .add p q
  | times a _ p => exact .times a p

def residues {r : Nat} (q : Nat) : List (VecQ r) → List (VecQ r)
  | [] => [OrderGraph.Normalization.zero]
  | v::xs => (List.range q).flatMap fun (i : Nat) =>
    (residues q xs).map fun y => plus (scale (i:Rat) v) y

private theorem residue_mem {r q : Nat} {xs : List (VecQ r)} {x : VecQ r}
    (h : x ∈ residues q xs) : ZSpan xs x := by
  induction xs generalizing x with
  | nil => simp [residues] at h; exact h.symm ▸ ZSpan.zero
  | cons v xs ih =>
    obtain ⟨a,_,t⟩ := List.mem_flatMap.mp h
    obtain ⟨y,p,rfl⟩ := List.mem_map.mp t
    rw [←Rat.intCast_natCast]
    exact .add (.times a (.gen _ (List.mem_cons_self ..))) (extendSpan v (ih p))

private theorem residue_cover {r q : Nat} (hq : 0 < q) {xs : List (VecQ r)} {x : VecQ r}
    (h : ZSpan xs x) :
    ∃ y z, y ∈ residues q xs ∧ ZSpan xs z ∧ x = plus y (scale (q:Rat) z) := by
  induction xs generalizing x with
  | nil =>
    have zero : x=OrderGraph.Normalization.zero := by
      induction h with
      | zero => rfl
      | gen _ m => contradiction
      | add _ _ h g => rw [h,g]; funext i; simp [plus,OrderGraph.Normalization.zero]; grind
      | times a _ h => rw [h]; funext i; simp [scale,OrderGraph.Normalization.zero]
    rw [zero]
    exact ⟨_,_,List.mem_singleton_self _,.zero,by
      funext i; simp [plus,scale,OrderGraph.Normalization.zero]; grind⟩
  | cons v xs ih =>
    obtain ⟨a,w,p,rfl⟩ := separate h
    obtain ⟨y,z,mem,t,rfl⟩ := ih p
    let i := (a % (q:Int)).toNat
    have lt : i < q := by
      have := Int.emod_lt_of_pos a (by omega : 0 < (q:Int))
      unfold i; omega
    refine ⟨_,_,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,List.mem_map.mpr ⟨y,mem,rfl⟩⟩,
      .add (.times (a/q) (.gen _ (List.mem_cons_self ..))) (extendSpan v t),?_⟩
    have eq : (a:Rat) = (i:Rat)+(q:Rat)*((a/(q:Int):Int):Rat) := by
      have h := Int.emod_add_mul_ediv a (q:Int)
      have g : (i:Int) + q*(a/(q:Int)) = a := by
        have := Int.emod_nonneg a (by omega : (q:Int) ≠ 0)
        unfold i; omega
      simpa only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast] using
        congrArg (fun z : Int => (z:Rat)) g.symm
    funext j
    simp only [plus,scale,eq]; grind


def rawRadical (C : ZMat n n) := (weightedChart (End.integralMap C).entry).latticeGenerators

theorem raw_mem {v : Flat n} (h : ZSpan (rawRadical C) v) :
    pack (End.integralMap (unpack v).floorRows) = v ∧
    ∃ ht : M*End.integralMap (unpack v).floorRows = End.integralMap (unpack v).floorRows*M,
      invisible M ⟨_,ht⟩ := by
  rw [rawRadical,Chart.integerKernel_iff _ (weighted_good _),weightedRows_iff,
    ←pack_unpack v,integer_iff] at h
  obtain ⟨w,z,eq⟩ := h
  have t : End.integralMap (unpack v).floorRows=unpack v := by
    rw [←eq,End.integral_floor]
  refine ⟨by rw [t,pack_unpack],?_⟩
  have c := (central_iff _ _).mp w.1
  have p : M*End.integralMap (unpack v).floorRows=End.integralMap (unpack v).floorRows*M := by
    rw [t,c]
  exact ⟨p,(weighted_iff M ⟨_,p⟩).mp (by dsimp only; rw [t]; exact w)⟩

theorem compress {v : Flat n} (h : ZSpan (rawRadical C) v) :
    D.Radical (D.takeBlock D (unpack v).floorRows) := by
  obtain ⟨_,ht,hz⟩ := raw_mem h
  refine ⟨D.extract D ht,?_⟩
  let a : Algebra M := ⟨_,ht⟩
  have u : D.incl D (D.takeBlock D (unpack v).floorRows) (D.extract D ht)=D.obj*a*D.obj := by
    apply Subtype.ext
    change End.integralMap _=End.integralMap _*End.integralMap _*End.integralMap _
    rw [←End.integral_comp,←End.integral_comp]; rfl
  rw [u]
  have z : proj M a=0 := ((quotient_image M).ker _).mpr hz
  exact ((quotient_image M).ker _).mp (by rw [(quotient_image M).mul,
    (quotient_image M).mul,z,mul_zero,zero_mul])

def radicalBox (q : Nat) :=
  (residues q (rawRadical C)).map fun v => D.takeBlock D (unpack v).floorRows

theorem radicalBox_sound {q : Nat} {J : ZMat d d} (h : J ∈ D.radicalBox q) :
    D.Radical J := by
  obtain ⟨v,p,rfl⟩ := List.mem_map.mp h
  exact D.compress (residue_mem p)


private theorem zscale (q : Nat) (R : ZMat n d) (x : SFTDimension.Vec n) (i : Fin d) :
    R (fun j=>(q:Int)*x j) i = (q:Int)*R x i := by
  induction q with
  | zero => simp [ZMat.zero]
  | succ q ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,ZMat.add,ih]

private theorem zsplit (q : Nat) (R U V : ZMat n n)
    (h : pack (End.integralMap R) =
      plus (pack (End.integralMap U)) (scale (q:Rat) (pack (End.integralMap V)))) :
    ∀ x i, R x i = U x i + (q:Int)*V x i := by
  have g : R.entry = fun i j=>U.entry i j + (q:Int)*V.entry i j := by
    funext i j
    have e := congrFun (congrFun (congrArg entries h) i) j
    have w : entries (plus (pack (End.integralMap U)) (scale (q:Rat) (pack (End.integralMap V)))) i j =
        entries (pack (End.integralMap U)) i j +
        (q:Rat)*entries (pack (End.integralMap V)) i j := rfl
    rw [w,entries_pack,entries_pack,entries_pack,End.integral_entry,
      End.integral_entry,End.integral_entry] at e
    apply Rat.intCast_inj.mp
    rwa [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast]
  let W : ZMat n n := ⟨fun x i=>U x i+(q:Int)*V x i,by
    intro x y i
    simp only [ZMat.add,Int.mul_add]
    omega⟩
  have e : R = W := by
    calc
      _ = ZMat.ofRows R.entry := R.expand.symm
      _ = ZMat.ofRows W.entry := congrArg ZMat.ofRows g
      _ = _ := W.expand
  rw [e]; intros; rfl

theorem radicalBox_complete {q : Nat} (hq : 0 < q) {J : ZMat d d} (h : D.Radical J) :
    ∃ U V : ZMat d d, U ∈ D.radicalBox q ∧ D.Radical V ∧
      ∀ x i, J x i=U x i + (q:Int)*V x i := by
  obtain ⟨f,w⟩ := h
  have span : ZSpan (rawRadical C) (pack (End.integralMap (D.block D J))) := by
    rw [rawRadical,Chart.integerKernel_iff _ (weighted_good _),weightedRows_iff,integer_iff]
    exact ⟨(weighted_iff M (D.incl D J f)).mpr w,_,rfl⟩
  obtain ⟨y,z,mem,t,eq⟩ := residue_cover hq span
  have ey := (raw_mem (C:=C) (residue_mem mem)).1
  have ez := (raw_mem t).1
  have e := zsplit q (D.block D J) (unpack y).floorRows (unpack z).floorRows (by rw [ey,ez,eq])
  refine ⟨_,_,List.mem_map.mpr ⟨y,mem,rfl⟩,D.compress t,?_⟩
  intro x i
  have a := congrArg (fun v => D.get v i) (funext (e (D.inc x)))
  dsimp only at a
  rw [block_act,D.retract,D.retract,ZMat.add,zscale] at a
  exact a


theorem Radical.advance {J : ZMat d d} (h : D.Radical J) (a : Nat) :
    D.Radical (J.mul (A.iter a)) := by
  obtain ⟨f,w⟩ := h
  have g : ∀ x, J.mul (A.iter a) (A x)=A (J.mul (A.iter a) x) := by
    intro x
    change A.iter a (J (A x))=_
    rw [f,ZMat.turn]; rfl
  refine ⟨g,?_⟩
  have eq : D.incl D (J.mul (A.iter a)) g=clock M^a*D.incl D J f := by
    apply Subtype.ext
    change End.integralMap _=(clock M^a).val*End.integralMap _
    rw [pow_val,←End.integral_power,←End.integral_comp]
    apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change D.inc (A.iter a (J (D.get x)))=C.iter a (D.inc (J (D.get x)))
    rw [D.output]
  have z : proj M (D.incl D J f)=0 := ((quotient_image M).ker _).mpr w
  rw [eq]
  exact ((quotient_image M).ker _).mp (by rw [(quotient_image M).mul,z,mul_zero])

/-- A zero-delay residue packet suffices even for loops presented with a nonzero delay.
After advancing the numerator to a multiple of the requested return period, it is
a pure return power plus a listed correction modulo q. -/
theorem kernel_cover (px : Primitive X) {q p : Nat} (hq : 0<q) (hp : 0<p)
    (s : Data X X) (h : Aff (P.readData P s).pair.x P.ideal.e) :
    ∃ (a : Nat) (U V : ZMat d d), p ∣ s.k+a ∧ U ∈ P.radicalBox q ∧ P.Radical V ∧
      ∀ x i, X.pow a (s.P x) i=X.pow (s.k+a) x i+U x i+(q:Int)*V x i := by
  obtain ⟨J,g,eq⟩ := (P.kernel_iff px s).mp h
  let a := s.k*p-s.k
  have c : p ∣ s.k+a := by
    unfold a
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp)]
    exact Nat.dvd_mul_left _ _
  obtain ⟨U,V,u,v,t⟩ := P.radicalBox_complete hq (Radical.advance P g a)
  refine ⟨a,U,V,c,u,v,fun x i=>?_⟩
  have z := t x i
  rw [ZMat.iter_integral] at z
  change X.pow a (J x) i=_ at z
  rw [funext (eq x),Mat.add,z,Mat.pow_add]; omega

/-- Each listed correction occurs after a delay divisible by the period,
as an elementary product, with the correction advanced by that delay. -/
theorem kernel_hit (px : Primitive X) {q p : Nat} (hp : 0<p)
    {U : ZMat d d} (h : U ∈ P.radicalBox q) :
    ∃ t, ∀ m ≥ t, ∃ R : Mat d d, Product X X R ∧
      ∀ x i, R x i=X.pow (m*p) x i+X.pow (m*p) (U x) i := by
  obtain ⟨t,c⟩ := (P.radical_realization px (P.radicalBox_sound h) 0).2
  refine ⟨t,fun m hm=>?_⟩
  obtain ⟨R,g,eq⟩ := c (m*p) (Nat.le_trans hm (Nat.le_mul_of_pos_right _ hp))
  exact ⟨R,g,fun x i=>by rw [eq,Mat.add]; rfl⟩

#print axioms kernel_iff
#print axioms radical_realization
#print axioms radicalBox_sound
#print axioms radicalBox_complete
#print axioms kernel_cover
#print axioms kernel_hit
end SFTDimension.ClockTrace.Summand

