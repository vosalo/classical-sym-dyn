import SFTDimension.SignedLattice

/-! Freeness of subgroups of a finite integer lattice, by taking a least
positive first coordinate and descending to the zero-coordinate kernel. -/
namespace SFTDimension.Signed

structure Subgroup (d : Nat) where
  has : Vec d → Prop
  zero : has (fun _ => 0)
  add : ∀ {u v}, has u → has v → has (fun i => u i + v i)
  neg : ∀ {u}, has u → has (fun i => -u i)

variable {d e : Nat}

def pad (x : Vec d) : Vec (d+1) := Fin.cases 0 x
@[simp] theorem pad_zero (x : Vec d) : pad x 0 = 0 := Fin.cases_zero
@[simp] theorem pad_succ (x : Vec d) (i : Fin d) : pad x i.succ = x i := Fin.cases_succ _

theorem pad_add (x y : Vec d) :
    pad (fun i => x i + y i) = fun j => pad x j + pad y j := by
  funext j; cases j using Fin.cases <;> simp

theorem pad_inj {x y : Vec d} (h : pad x = pad y) : x = y := by
  funext i; simpa using congrFun h i.succ

def extend (B : ZMat e d) : ZMat e (d+1) where
  act x := pad (B x)
  add x y i := by
    rw [show B (fun j => x j + y j) = _ from funext (B.add x y),pad_add]

namespace Subgroup
variable (H : Subgroup d)

theorem scale {u : Vec d} (h : H.has u) (k : Int) :
    H.has (fun i => k * u i) := by
  have aux (n : Nat) : H.has (fun i => (n:Int) * u i) := by
    induction n with
    | zero => simpa using H.zero
    | succ n ih => simpa [Int.add_mul] using H.add ih h
  cases k with
  | ofNat m => exact aux m
  | negSucc m => simpa [Int.negSucc_eq,Int.neg_mul] using H.neg (aux (m+1))

private theorem leastNat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ m, m < n ∧ P m
    · obtain ⟨m,hl,hp⟩ := hm
      exact ih m hl hp
    exact ⟨n,hn,fun m hp => Nat.le_of_not_gt (fun hl => hm ⟨m,hl,hp⟩)⟩

def kernel (H : Subgroup (d+1)) : Subgroup d where
  has x := H.has (pad x)
  zero := by
    rw [show pad (fun _ : Fin d => 0) = fun _ => 0 by
      funext i; cases i using Fin.cases <;> simp]
    exact H.zero
  add := by intro x y hx hy; rw [pad_add]; exact H.add hx hy
  neg := by
    intro x hx
    rw [show pad (fun i => -x i) = fun i => -pad x i by
      funext i; cases i using Fin.cases <;> simp]
    exact H.neg hx

theorem generator (H : Subgroup (d+1)) (h : ∃ x, H.has x ∧ 0 < x 0) :
    ∃ v, H.has v ∧ 0 < v 0 ∧ ∀ x, H.has x → ∃ k : Int, x 0 = k * v 0 := by
  let P (n : Nat) := ∃ x, H.has x ∧ 0 < x 0 ∧ x 0 = (n:Int)
  have ex : ∃ n, P n := by
    obtain ⟨x,hx,hp⟩ := h
    exact ⟨(x 0).toNat,x,hx,hp,by omega⟩
  obtain ⟨n,⟨v,hv,hp,eq⟩,lo⟩ := leastNat P ex
  refine ⟨v,hv,hp,fun x hx => ?_⟩
  let k := x 0 / v 0
  let u := fun i => x i + -(k * v i)
  have hu : H.has u := H.add hx (H.neg (H.scale hv k))
  have he : u 0 = x 0 % v 0 := by
    have := Int.emod_add_mul_ediv (x 0) (v 0)
    unfold u k; rw [Int.mul_comm]; omega
  have hl := Int.emod_nonneg (x 0) (by omega : v 0 ≠ 0)
  have hh := Int.emod_lt_of_pos (x 0) hp
  by_cases pos : 0 < u 0
  · have := lo (u 0).toNat ⟨u,hu,pos,by omega⟩
    omega
  refine ⟨k,?_⟩
  unfold u at *; omega

def adjoin (B : ZMat e (d+1)) (v : Vec (d+1)) : ZMat (e+1) (d+1) where
  act x i := B (fun j => x j.succ) i + x 0 * v i
  add x y i := by
    rw [B.add (fun j => x j.succ) (fun j => y j.succ),Int.add_mul]
    omega

theorem basis (H : Subgroup d) :
    ∃ (m : Nat) (B : ZMat m d), Function.Injective B.act ∧ ∀ u, H.has u ↔ ∃ x, B x = u := by
  classical
  induction d with
  | zero =>
    refine ⟨0,integral (Mat.id 0),fun _ _ h => h,fun u => ⟨fun _ => ⟨u,rfl⟩,fun _ => ?_⟩⟩
    rw [show u = fun _ => 0 from funext (fun i => Fin.elim0 i)]
    exact H.zero
  | succ d ih =>
    obtain ⟨m,B,inj,hb⟩ := ih H.kernel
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
      refine ⟨m+1,adjoin C v,?_,fun u => ⟨?_,?_⟩⟩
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
    · refine ⟨m,C,ci,fun u => ⟨fun hu => cs u hu ?_,?_⟩⟩
      · have a : ¬ 0 < u 0 := fun h => pos ⟨u,hu,h⟩
        have b : ¬ 0 < -u 0 := fun h => pos ⟨_,H.neg hu,h⟩
        omega
      · rintro ⟨x,rfl⟩; exact cm _

end Subgroup
end SFTDimension.Signed
