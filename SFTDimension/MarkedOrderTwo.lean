import SFTDimension.MarkedTransfer
import SFTDimension.TwoTailBoundary
import SFTDimension.MissingTrace
import SFTDimension.HubReturnObstruction

/-! Complete arithmetic criterion for marked equivalence in the
positive two-vertex case. This is not a criterion for unmarked SSE. -/
namespace SFTDimension.MarkerBoundary
open Bipartite MissingPeriod

theorem trace_two (s p q r : Nat) :
    trace ((mat s p q r).pow 2) = s*s + q*p + (p*q + r*r) := by
  unfold trace
  rw [show List.finRange 2 = [0,1] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  apply Int.natCast_inj.mp
  simp [Int.natCast_add,Int.natCast_mul,mult_cast,Mat.pow,Mat.id,Mat.thenM,
    mat,pairVec,unitVec]

theorem product_necessary {s p q r p' q' : Nat}
    (F : BlockIso (mat s p q r) (mat s p' q' r)) : p*q = p'*q' := by
  have eq : trace ((mat s p q r).pow 2) = trace ((mat s p' q' r).pow 2) := by
    rw [trace_eq_total _ (by decide : 0<2),trace_eq_total _ (by decide : 0<2)]
    have h := funext (PeriodicAction.count_eq F)
    rw [h]
  rw [trace_two,trace_two,Nat.mul_comm q p,Nat.mul_comm q' p'] at eq
  omega

theorem marked_iff (s p q r p' q' : Nat)
    (hs : 0<s) (hr : 0<r) (hq : 0<q) :
    MarkedEq (mat s p q r) (mat s p' q' r) ↔
      p*q = p'*q' ∧ (∃ n, q ∣ q'*(s*r)^n) ∧ (∃ n, q' ∣ q*(s*r)^n) := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨a,b,c,d⟩ := mult_mat s p q r
    obtain ⟨a',b',c',d'⟩ := mult_mat s p' q' r
    have e₁ : 0<mult (mat s p q r) 0 0 := by rwa [a]
    have e₂ : 0<mult (mat s p' q' r) 0 0 := by rwa [a']
    have e₃ : mult (mat s p' q' r) 1 1 * mult (mat s p' q' r) 0 0 =
        mult (mat s p q r) 1 1 * mult (mat s p q r) 0 0 := by rw [a,a',d,d']
    have f₁ := TwoTailBoundary.entrance_dvd e₁ e₂ e₃ F h (by rwa [d])
    have f₂ := TwoTailBoundary.entrance_dvd e₂ e₁ e₃.symm F.flip (flip_preserves h) (by rwa [d'])
    rw [a,c,c',d,Nat.mul_comm r s] at f₁
    rw [a',c,c',d',Nat.mul_comm r s] at f₂
    exact ⟨product_necessary F,⟨F.m,f₁⟩,⟨F.n,f₂⟩⟩
  · rintro ⟨e,h,h'⟩
    exact sufficient s p q r p' q' hq e h h'


theorem dvd_pow_bound {b d n : Nat} (hd : 0<d) (h : d ∣ b^n) : d ∣ b^d := by
  induction n generalizing d with
  | zero =>
    have e : d=1 := Nat.dvd_one.mp (by simpa using h)
    subst d
    exact Nat.one_dvd _
  | succ n ih =>
    rw [Nat.pow_succ'] at h
    obtain ⟨a,c,ha,hc,rfl⟩ := Nat.dvd_mul.mp h
    have hcpos : 0<c := by
      by_cases z : c=0
      · simp [z] at hd
      · omega
    have cp := ih hcpos hc
    by_cases ae : a=1
    · simpa [ae] using cp
    · have ha' : 0<a := by
        by_cases z : a=0
        · simp [z] at hd
        · omega
      have ac : c+1≤a*c := by
        have le := Nat.mul_le_mul_right c (show 2≤a by omega)
        omega
      have dp : a*c ∣ b^(c+1) := by
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul ha cp
      exact Nat.dvd_trans dp (Nat.pow_dvd_pow _ ac)

theorem dvd_scale_bound {b d e n : Nat} (hd : 0<d)
    (h : d ∣ e*b^n) : d ∣ e*b^d := by
  obtain ⟨a,c,ha,hc,rfl⟩ := Nat.dvd_mul.mp h
  have hcpos : 0<c := by
    by_cases z : c=0
    · simp [z] at hd
    · omega
  have ha' : 0<a := by
    by_cases z : a=0
    · simp [z] at hd
    · omega
  have le : c≤a*c := by
    simpa using Nat.mul_le_mul_right c (show 1≤a by omega)
  exact Nat.mul_dvd_mul ha (Nat.dvd_trans (dvd_pow_bound hcpos hc) (Nat.pow_dvd_pow _ le))


theorem trace_one (s p q r : Nat) :
    trace ((mat s p q r).pow 1) = s+r := by
  unfold trace
  rw [show List.finRange 2 = [0,1] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  apply Int.natCast_inj.mp
  simp [Int.natCast_add,mult_cast,Mat.pow,Mat.id,Mat.thenM,mat,pairVec,unitVec]

theorem trace_deleted (s p q r : Nat) :
    trace ((HubReturnObstruction.deletion (mat s p q r) 0).pow 1) = r := by
  have eq : (HubReturnObstruction.deletion (mat s p q r) 0).pow 1 =
      HubReturnObstruction.deletion (mat s p q r) 0 := by
    apply Mat.ext
    funext x
    rfl
  rw [eq]
  unfold trace
  rw [show List.finRange 2 = [0,1] by decide]
  simp [HubReturnObstruction.deletion_mult,(mult_mat s p q r).2.2.2]

theorem loop_necessary {s p q r s' p' q' r' : Nat}
    (F : BlockIso (mat s p q r) (mat s' p' q' r'))
    (h : Preserves F) : s=s' ∧ r=r' := by
  let G := HubReturnObstruction.avoidIso (v:=0) (w:=0) F (fun x i => (h x i).symm)
  have he : trace ((HubReturnObstruction.deletion (mat s p q r) 0).pow 1) =
      trace ((HubReturnObstruction.deletion (mat s' p' q' r') 0).pow 1) := by
    rw [trace_eq_total _ (by decide : 0<1),trace_eq_total _ (by decide : 0<1)]
    rw [funext (PeriodicAction.count_eq G)]
  rw [trace_deleted,trace_deleted] at he
  have eq : trace ((mat s p q r).pow 1) = trace ((mat s' p' q' r').pow 1) := by
    rw [trace_eq_total _ (by decide : 0<1),trace_eq_total _ (by decide : 0<1)]
    rw [funext (PeriodicAction.count_eq F)]
  rw [trace_one,trace_one] at eq
  exact ⟨by omega,he⟩

def markedTest (s p q r s' p' q' r' : Nat) : Bool :=
  decide (s=s' ∧ r=r' ∧ p*q=p'*q' ∧ q ∣ q'*(s*r)^q ∧ q' ∣ q*(s*r)^q')

theorem markedTest_correct (s p q r s' p' q' r' : Nat)
    (hs : 0<s) (hr : 0<r) (hq : 0<q) (hq' : 0<q') :
    markedTest s p q r s' p' q' r' = true ↔
      MarkedEq (mat s p q r) (mat s' p' q' r') := by
  rw [markedTest,decide_eq_true_iff]
  constructor
  · rintro ⟨rfl,rfl,pr,hu,hv⟩
    exact (marked_iff s p q r p' q' hs hr hq).mpr ⟨pr,⟨q,hu⟩,⟨q',hv⟩⟩
  · rintro ⟨F,h⟩
    obtain ⟨es,er⟩ := loop_necessary F h
    subst s'; subst r'
    obtain ⟨pr,⟨n,hu⟩,⟨m,hv⟩⟩ := (marked_iff s p q r p' q' hs hr hq).mp ⟨F,h⟩
    exact ⟨rfl,rfl,pr,dvd_scale_bound hq hu,dvd_scale_bound hq' hv⟩

end SFTDimension.MarkerBoundary
