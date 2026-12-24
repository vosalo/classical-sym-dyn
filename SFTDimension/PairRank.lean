import SFTDimension.SignedLift

/-!
The space of pairs at a cut through an integral shift equivalence has
a free integral basis of rank at most the sum of the endpoint ranks.
The endpoint bases can be chosen to keep the original coordinates.
-/
namespace SFTDimension.Signed
variable {d e k : Nat} {A : ZMat d d} {B : ZMat e e} {R : ZMat d e} {S : ZMat e d}

structure Slice (h : IntegralSE A B R S k) (i : Nat) where
  m : Nat
  rank : m ≤ d+e
  V : ZMat m d
  W : ZMat m e
  inj : ∀ x y, V x = V y → W x = W y → x = y
  sp : ∀ v w, (R v = B.iter i w ∧ A.iter (k-i) v = S w) ↔ ∃ z, V z = v ∧ W z = w

namespace Slice
variable (h : IntegralSE A B R S k)

def start : Slice h 0 where
  m := d
  rank := by omega
  V := integral (Mat.id d)
  W := R
  inj := fun _ _ e _ => e
  sp := by
    intro v w
    constructor
    · exact fun ⟨eq,_⟩ => ⟨v,rfl,eq⟩
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨rfl,(h.rs z).symm⟩

def stop : Slice h k where
  m := e
  rank := by omega
  V := S
  W := integral (Mat.id e)
  inj := fun _ _ _ e => e
  sp := by
    intro v w
    rw [Nat.sub_self]
    constructor
    · exact fun ⟨_,eq⟩ => ⟨w,eq.symm,rfl⟩
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨h.sr z,rfl⟩

end Slice

namespace Subgroup

/-- As in `Subgroup.basis`, eliminating one coordinate uses at most
one new generator, even if the subgroup is not saturated. -/
theorem basis_rank (H : Subgroup d) :
    ∃ (m : Nat) (B : ZMat m d), m ≤ d ∧ Function.Injective B.act ∧ ∀ u, H.has u ↔ ∃ x, B x = u := by
  classical
  induction d with
  | zero =>
    refine ⟨0,integral (Mat.id 0),Nat.le_refl _,fun _ _ h => h,fun u => ⟨fun _ => ⟨u,rfl⟩,fun _ => ?_⟩⟩
    rw [show u = fun _ => 0 from funext (fun i => Fin.elim0 i)]
    exact H.zero
  | succ d ih =>
    obtain ⟨m,B,rank,inj,hb⟩ := ih H.kernel
    let C := extend B
    have ci : Function.Injective C.act := fun _ _ he => inj (pad_inj he)
    have cz (u) : C u 0 = 0 := pad_zero (B u)
    have cm (x) : H.has (C x) := (hb _).mpr ⟨x,rfl⟩
    have cs (u) (hu : H.has u) (hz : u 0 = 0) : ∃ x, C x = u := by
      let y : Vec d := fun j => u j.succ
      have hy : pad y = u := by
        funext i; cases i using Fin.cases <;> simp [y,hz]
      obtain ⟨x,hx⟩ := (hb y).mp (show H.has (pad y) by rw [hy]; exact hu)
      exact ⟨x,(congrArg pad hx).trans hy⟩
    by_cases pos : ∃ x, H.has x ∧ 0 < x 0
    · obtain ⟨v,hv,hp,gen⟩ := H.generator pos
      refine ⟨m+1,adjoin C v,Nat.succ_le_succ rank,?_,fun u => ⟨?_,?_⟩⟩
      · intro x y he
        have h := congrFun he 0
        simp only [adjoin,cz,Int.zero_add] at h
        have h0 := Int.eq_of_mul_eq_mul_right (by omega : v 0 ≠ 0) h
        have he' : (fun i : Fin m => x i.succ) = fun i => y i.succ := by
          apply ci
          funext i
          have h := congrFun he i
          simp only [adjoin,h0] at h
          omega
        funext i; cases i using Fin.cases
        · exact h0
        · exact congrFun he' _
      · intro hu
        obtain ⟨k,hk⟩ := gen u hu
        obtain ⟨x,hx⟩ := cs _ (H.add hu (H.neg (H.scale hv k))) (by rw [hk]; omega)
        refine ⟨Fin.cases k x,?_⟩
        funext i
        simp only [adjoin, Fin.cases_zero,Fin.cases_succ,hx]
        omega
      · rintro ⟨x,rfl⟩
        exact H.add (cm _) (H.scale hv _)
    · refine ⟨m,C,Nat.le_succ_of_le rank,ci,fun u => ⟨fun hu => cs u hu ?_,?_⟩⟩
      · have a : ¬ 0 < u 0 := fun h => pos ⟨u,hu,h⟩
        have b : ¬ 0 < -u 0 := fun h => pos ⟨_,H.neg hu,h⟩
        omega
      · rintro ⟨x,rfl⟩; exact cm _

end Subgroup

theorem pair_basis_rank (H : Vec d → Vec e → Prop) (zero : H (fun _ => 0) (fun _ => 0))
    (add : ∀ {x y u v}, H x y → H u v → H (fun i => x i + u i) (fun i => y i + v i))
    (neg : ∀ {x y}, H x y → H (fun i => -x i) (fun i => -y i)) :
    ∃ (m : Nat) (P : ZMat m d) (Q : ZMat m e), m ≤ d+e ∧
      (∀ x y, P x = P y → Q x = Q y → x = y) ∧
      (∀ x y, H x y ↔ ∃ z, P z = x ∧ Q z = y) := by
  let l : Fin d → Fin (d+e) := fun i => ⟨i.val,by omega⟩
  let r : Fin e → Fin (d+e) := fun i => ⟨d+i.val,by omega⟩
  let G : Subgroup (d+e) := {
    has := fun z => H (z ∘ l) (z ∘ r)
    zero := zero
    add := fun a b => add a b
    neg := fun a => neg a }
  obtain ⟨m,M,rank,h,hM⟩ := G.basis_rank
  let P : ZMat m d := ⟨fun x => M x ∘ l,fun x y i => M.add x y (l i)⟩
  let Q : ZMat m e := ⟨fun x => M x ∘ r,fun x y i => M.add x y (r i)⟩
  refine ⟨m,P,Q,rank,?_,?_⟩
  · intro x y a b
    apply h
    funext i
    by_cases c : i.val < d
    · have eq : i = l ⟨i.val,c⟩ := Fin.ext rfl
      rw [eq]
      exact congrFun a _
    · have eq : i = r ⟨i.val-d,by omega⟩ := Fin.ext (by simp [r]; omega)
      rw [eq]
      exact congrFun b _
  · intro x y
    constructor
    · intro a
      let z : Vec (d+e) := fun i => if w : i.val < d then x ⟨i.val,w⟩ else y ⟨i.val-d,by omega⟩
      have hl : z ∘ l = x := by funext i; simp [z,l]
      have hr : z ∘ r = y := by funext i; simp [z,r]; intro h; omega
      have hz : G.has z := by change H (z ∘ l) (z ∘ r); rw [hl,hr]; exact a
      obtain ⟨w,hw⟩ := (hM z).mp hz
      exact ⟨w,(congrArg (· ∘ l) hw).trans hl,(congrArg (· ∘ r) hw).trans hr⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (hM _).mpr ⟨z,rfl⟩

theorem Slice.nonempty (h : IntegralSE A B R S k) (i : Nat) : Nonempty (Slice h i) := by
  let H := fun v u => R v = B.iter i u ∧ A.iter (k-i) v = S u
  have add : ∀ {v u p q}, H v u → H p q →
      H (fun j => v j + p j) (fun j => u j + q j) := by
    rintro v u p q ⟨a,b⟩ ⟨c,g⟩
    constructor
    · rw [funext (R.add _ _),funext ((B.iter i).add _ _),a,c]
    · rw [funext ((A.iter (k-i)).add _ _),funext (S.add _ _),b,g]
  have neg : ∀ {v u}, H v u → H (fun j => -v j) (fun j => -u j) := by
    rintro v u ⟨a,b⟩
    constructor
    · rw [funext (R.neg _),funext ((B.iter i).neg _),a]
    · rw [funext ((A.iter (k-i)).neg _),funext (S.neg _),b]
  obtain ⟨m,V,W,rank,inj,sp⟩ := pair_basis_rank H (by simp [H]) add neg
  exact ⟨⟨m,rank,V,W,inj,sp⟩⟩

end SFTDimension.Signed
