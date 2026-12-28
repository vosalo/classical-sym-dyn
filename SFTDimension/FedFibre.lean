import SFTDimension.FedKernel
import SFTDimension.PairedProduct
import SFTDimension.ArithMixMod

/-! A finite list of positive representatives for every projective-kernel
residue. The two delays are aligned exactly before comparing residues. -/
namespace SFTDimension.ClockTrace.Summand
open OrderGraph.RationalCoordinate Signed Signed.Effective
open TerminalReadout JointSigned ArithMixMod Bipartite
variable {n d : Nat} {C : ZMat n n} {X : Mat d d} (P : Summand C (integral X))

private def hitTest (p : Nat) (U : ZMat d d) (s : Data X X) : Bool :=
  decide (p ∣ s.k ∧ ∀ i j, s.P (unitVec i) j=X.pow s.k (unitVec i) j + X.pow s.k (U (unitVec i)) j)

private theorem listed_hit (px : Primitive X) {p q : Nat} (hp : 0 < p)
    {U : ZMat d d} (h : U ∈ P.radicalBox q) :
    ∃ s : Data X X, hitTest p U s = true := by
  obtain ⟨t,c⟩ := P.kernel_hit px hp h
  obtain ⟨R,g,eq⟩ := c t (Nat.le_refl _)
  obtain ⟨S,m,r⟩ := PairedProduct.enrich g
  have se := (r.padL (t*p)).se
  rw [Nat.add_comm m] at se
  refine ⟨⟨R,_,t*p,m,se⟩,decide_eq_true ?_⟩
  exact ⟨Nat.dvd_mul_left _ _,fun i j=>eq (unitVec i) j⟩

def kernelList (px : Primitive X) (p q : Nat) (hp : 0 < p) : List (Data X X) :=
  (P.radicalBox q).attach.map fun U =>
    (obtainData (hitTest p U.val) (P.listed_hit px hp U.property)).val

theorem kernelList_sound (px : Primitive X) {p q : Nat} (hp : 0 < p)
    {s : Data X X} (h : s ∈ P.kernelList px p q hp) :
    Aff (P.readData P s).pair.x P.ideal.e := by
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp h
  let s := obtainData (hitTest p U.val) (P.listed_hit px hp U.property)
  have he := (of_decide_eq_true s.property).2
  apply (P.kernel_iff px _).mpr
  refine ⟨_,Radical.advance P (P.radicalBox_sound U.property) s.val.k,?_⟩
  change ∀ x i, s.val.P x i=X.pow s.val.k x i + (integral X).iter s.val.k (U.val x) i
  rw [ZMat.iter_integral]
  let R : ZMat d d := ⟨fun x i=>X.pow s.val.k x i+X.pow s.val.k (U.val x) i,by
    intro x y i
    simp only [Mat.add,funext (U.val.add _ _)]
    omega⟩
  have a : (integral s.val.P).entry=R.entry := funext fun i=>funext (he i)
  have b : integral s.val.P=R := by
    calc
      _ = ZMat.ofRows (integral s.val.P).entry := (integral s.val.P).expand.symm
      _ = ZMat.ofRows R.entry := congrArg ZMat.ofRows a
      _ = _ := R.expand
  exact fun x i=>congrArg (fun z : ZMat d d=>z x i) b


private theorem repeat_plus {r l q j : Nat} (h : EqM q (X.pow l) (X.pow (l+r)))
    (more : l ≤ j) {v : Nat} (hv : r ∣ v) : EqM q (X.pow j) (X.pow (j+v)) := by
  have pow (a b) : (X.pow a).thenM (X.pow b)=X.pow (a+b) := (Mat.ext (funext (X.pow_add _ _))).symm
  obtain ⟨i,rfl⟩ := hv
  induction i with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .refl _ _
  | succ i ih =>
    have e := h.mul (EqM.refl q (X.pow (j+r*i-l)))
    rw [pow,pow,Nat.add_sub_of_le (by omega : l ≤ j+r*i),
      show l+r+(j+r*i-l)=j+r*(i+1) by rw [Nat.mul_succ]; omega] at e
    exact ih.trans e

private theorem scale_q (q : Nat) (R : Mat d d) (x : Vec d) (i : Fin d) :
    R (fun j=>(q:Int)*x j) i = (q:Int)*R x i := by
  induction q with
  | zero => simp [Mat.zero]
  | succ q ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Mat.add,ih]

theorem kernelList_cover (px : Primitive X) {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (s : Data X X) (h : Aff (P.readData P s).pair.x P.ideal.e) :
    ∃ t ∈ P.kernelList px p q hp, (∀ i, 0<i → chi t.iso i=0) ∧
      ∃ a b : Nat, s.k+a=t.k+b ∧ p ∣ s.k+a ∧
        EqM q (s.P.thenM (X.pow a)) (t.P.thenM (X.pow b)) := by
  obtain ⟨r,hr,per⟩ := ArithMixMod.periodic hq X (Nat.le_refl _)
  obtain ⟨a,U,V,multp,mem,_,eq⟩ := P.kernel_cover px hq (Nat.mul_pos hp hr) s h
  have pp := Nat.dvd_trans (Nat.dvd_mul_right _ _) multp
  have rr := Nat.dvd_trans (Nat.dvd_mul_left _ _) multp
  let t := (obtainData (hitTest p U) (P.listed_hit px hp mem)).val
  have hit : hitTest p U t = true := (obtainData _ (P.listed_hit px hp mem)).property
  have tm : t ∈ P.kernelList px p q hp := List.mem_map.mpr
    ⟨⟨U,mem⟩,List.mem_attach ..,rfl⟩
  have te := of_decide_eq_true hit
  have u := P.loop_unipotent px t (P.kernelList_sound px hp tm)
  let c := q^d*p
  have big : q^d ≤ c := Nat.le_mul_of_pos_right _ hp
  refine ⟨t,tm,fun _ hi=>chi_unipotent u hi,a+(t.k+c),c+(s.k+a),by omega,?_,?_⟩
  · rw [←Nat.add_assoc]
    exact Nat.dvd_add pp (Nat.dvd_add te.1 (Nat.dvd_mul_left _ _))
  apply EqM.trans _ ((EqM.refl q t.P).mul (repeat_plus per big rr))
  have g := repeat_plus per (by omega : q^d ≤ t.k+c) rr
  intro i j
  have k := congrArg (fun x : Nat => (x:Int)) (g i j)
  dsimp only at k
  rw [Int.natCast_emod,Int.natCast_emod,mult_cast,mult_cast,
    Nat.add_comm (t.k+c) (s.k+a),Mat.pow_add] at k
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,mult_cast,mult_cast]
  change X.pow (a+(t.k+c)) (s.P (unitVec i)) j % (q:Int) = X.pow c (t.P (unitVec i)) j % (q:Int)
  rw [Mat.pow_add,funext (eq _),Mat.add,scale_q,Int.add_mul_emod_self_left,Mat.add,
    funext (te.2 i),Mat.add,←Mat.pow_add,←Mat.pow_add]
  rw [Int.add_emod,← k,←Int.add_emod]

  rw [Mat.pow_add,Mat.pow_add]

#print axioms kernelList
#print axioms kernelList_cover
#print axioms kernelList_sound
end SFTDimension.ClockTrace.Summand
