import SFTDimension.FedCongruence
import SFTDimension.FedPair
import SFTDimension.DimScalars
import SFTDimension.MarkedQuotientComposition

/-! Primitive dimension image modulo an arbitrary positive integer. -/
namespace SFTDimension.CycleFire
open Signed Signed.Effective ArithMixMod Dim JointSigned Bipartite
variable {d r z : Nat} {P : Mat d d} {Q : Mat r r} {s t w : Data P Q}

def Congruent (z : Nat) (s t : Data P Q) :=
  ∃ a b : Nat, s.k+a=t.k+b ∧ EqM z (adv s a) (adv t b)

theorem Congruent.trans (h : Congruent z s t) (u : Congruent z t w) : Congruent z s w := by
  obtain ⟨a,b,e,f⟩ := h
  obtain ⟨c,l,j,g⟩ := u
  refine ⟨a+c,l+b,by omega,?_⟩
  have v := f.mul (EqM.refl z (Q.pow c))
  have p := g.mul (EqM.refl z (Q.pow b))
  rw [←adv_add,←adv_add,Nat.add_comm b c] at v
  rw [←adv_add,←adv_add] at p
  exact v.trans p

def congruenceTest (z : Nat) (s t : Data P Q) :=
  decide (EqM z (adv s (t.k+z^r)) (adv t (s.k+z^r)))

theorem congruenceTest_iff (hz : 0 < z) :
    congruenceTest z s t = true ↔ Congruent z s t := by
  rw [congruenceTest,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨_,_,by omega,h⟩
  · rintro ⟨a,b,e,f⟩
    obtain ⟨p,hp,u⟩ := repeat_mod (Q:=Q) hz (Nat.le_refl _)
    let L := z^r+p*a
    have le : a ≤ t.k+L := Nat.le_trans (Nat.le_mul_of_pos_left _ hp)
      (by unfold L; omega)
    have g := f.mul (EqM.refl z (Q.pow (t.k+L-a)))
    rw [←adv_add,←adv_add,Nat.add_sub_of_le le,show b+(t.k+L-a)=s.k+L by omega,
      adv_add,adv_add t s.k L] at g
    rw [adv_add,adv_add t s.k (z^r)]
    exact ((EqM.refl _ _).mul (u a)).trans (g.trans ((EqM.refl _ _).mul (u a).symm))

def markedMod (p : Primitive P) (q : Primitive Q) (z : Nat) (hz : 0 < z) (s : Data P Q) :=
  (congruenceList p q z hz).any fun t =>
    congruenceTest z s t && decide (screen P Q t.P t.Q t.k t.l = some true)

theorem markedMod_iff (p : Primitive P) (q : Primitive Q) (hz : 0 < z) (s : Data P Q) :
    markedMod p q z hz s = true ↔ ∃ t : Data P Q, Congruent z s t ∧
      ∃ F : BlockIso P Q, PlaqueAction.canonical F=t.iso.act := by
  simp only [markedMod,List.any_eq_true,Bool.and_eq_true,congruenceTest_iff hz,
    decide_eq_true_eq,ExactRange.screen_realization p q]
  constructor
  · rintro ⟨t,_,g,_,w⟩
    exact ⟨t,g,w⟩
  · rintro ⟨u,g,h⟩
    obtain ⟨t,m,a,c⟩ := congruence_cover p q hz u
    exact ⟨t,m,g.trans c,t.h,(ExactRange.canonical_range p q t.iso).mpr
      (same_compatible p q u t a ((ExactRange.canonical_range p q u.iso).mp h))⟩


private theorem rows_dvd {R S : Mat d r} (h : EqM z R S) :
    ∀ x j, (z:Int) ∣ R x j - S x j := by
  apply vec_ind
  · intro j; simp
  · intro i j
    have e := congrArg (fun n : Nat=>(n:Int)) (h i j)
    dsimp only at e
    rw [Int.natCast_emod,Int.natCast_emod,mult_cast,mult_cast] at e
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  · intro x y g p j
    rw [Mat.add,Mat.add,show R x j+R y j-(S x j+S y j)=R x j-S x j+(R y j-S y j) by omega]
    exact Int.dvd_add (g j) (p j)
  · intro x g j
    rw [Mat.neg,Mat.neg,show -R x j - -S x j = -(R x j - S x j) by omega]
    exact Int.dvd_neg.mpr (g j)

private theorem row_dvd_cast {R S : Mat d r} {i : Fin d}
    (h : ∀ j, (z:Int) ∣ R (unitVec i) j - S (unitVec i) j) :
    ∀ j, mult R i j % z = mult S i j % z := by
  intro j
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,mult_cast,mult_cast]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (h j))

private theorem scale_copies (z : Nat) (R : Mat r r) (x : Vec r) (i : Fin r) :
    R (fun j=>(z:Int)*x j) i = (z:Int)*R x i := by
  induction z with
  | zero => simp
  | succ z ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Mat.add,ih]

/-- Equality of the induced maps into the dimension group modulo z. -/
theorem congruent_iff (z : Nat) (s t : Data P Q) :
    Congruent z s t ↔ ∀ x, ∃ y, s.iso.act x + -(t.iso.act x) = copies z y := by
  have p : Represents s.iso.act s.P s.k := map_rep _ s.h.forward _
  have q : Represents t.iso.act t.P t.k := map_rep _ t.h.forward _
  constructor
  · rintro ⟨a,b,e,f⟩ x
    obtain ⟨n,v,rfl⟩ := stage_surj x
    let u : Vec r := fun j=>(rows_dvd f v j).choose
    refine ⟨stage Q (n+(t.k+b)) u,?_⟩
    rw [p.pad a,q.pad b,e,← stage_neg,←stage_add,copies_stage]
    exact congrArg (stage Q _) (funext fun j=>(rows_dvd f v j).choose_spec)
  · intro h
    let R := adv s t.k
    let S := adv t s.k
    have per (i : Fin d) : ∃ n, ∀ k ≥ n, ∀ j,
        (z:Int) ∣ Q.pow k (R (unitVec i)) j - Q.pow k (S (unitVec i)) j := by
      obtain ⟨x,g⟩ := h (stage P 0 (unitVec i))
      obtain ⟨l,v,rfl⟩ := stage_surj x
      rw [p.pad t.k,q.pad s.k,Nat.add_comm t.k s.k,Nat.zero_add,← stage_neg,
        ←stage_add,copies_stage,eq_stage] at g
      obtain ⟨n,c⟩ := g
      refine ⟨n,fun k le j => ⟨Q.pow (k+(s.k+t.k)-l) v j,?_⟩⟩
      have u := congrFun (c (k+(s.k+t.k)) (by omega)) j
      rw [Nat.add_sub_cancel,Mat.add,Mat.neg,scale_copies] at u
      exact u
    obtain ⟨n,c⟩ := uniform_fin per
    refine ⟨t.k+n,s.k+n,by omega,?_⟩
    rw [adv_add,adv_add t]
    exact fun i=>row_dvd_cast (c n (Nat.le_refl _) i)

theorem markedMod_canonical (p : Primitive P) (q : Primitive Q) (hz : 0 < z) (s : Data P Q) :
    markedMod p q z hz s = true ↔ ∃ F : BlockIso P Q, ∀ x, ∃ y,
      s.iso.act x + -(PlaqueAction.canonical F x) = copies z y := by
  rw [markedMod_iff p q hz s]
  constructor
  · rintro ⟨t,h,F,u⟩
    exact ⟨F,by rw [u]; exact (congruent_iff z s t).mp h⟩
  · rintro ⟨F,h⟩
    let V : Iso P Q := ⟨PlaqueAction.canonical F,PlaqueAction.canonical F.flip,
      PlaqueAction.canonical_morphism F,PlaqueAction.canonical_morphism F.flip,
      MarkedQuotientComposition.canonical_flip_left F,
      MarkedQuotientComposition.canonical_flip_right F⟩
    obtain ⟨t,e⟩ := Data.covers V
    exact ⟨t,(congruent_iff z s t).mpr (by rw [e]; exact h),F,e.symm⟩

#print axioms congruent_iff
#print axioms congruenceTest_iff
#print axioms markedMod
#print axioms markedMod_iff
#print axioms markedMod_canonical
end SFTDimension.CycleFire

