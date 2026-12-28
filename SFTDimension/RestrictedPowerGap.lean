import SFTDimension.BridgeGrowth
import SFTDimension.HubReturnObstruction

/-! A primitive nontrivial adjacency matrix has strictly larger
row-growth at some common positive length than the adjacency matrix
with a chosen vertex deleted. The proof uses only integer path
counts, with the deleted vertex retained as a zero row and column.
No primitivity of the deletion is required. -/
namespace SFTDimension.RestrictedPowerGap
open Bipartite

variable {d e f : Nat}

def fsum (l : List α) (g : α → Nat) : Nat := (l.map g).sum
def nsum (f : Fin d → Nat) : Nat := fsum (List.finRange d) f

theorem fsum_mono (l : List α) (g h : α → Nat) (le : ∀ i ∈ l, g i≤h i) :
    fsum l g≤fsum l h := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [fsum,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le _ List.mem_cons_self)
      (ih fun j hj=>le j (List.mem_cons_of_mem _ hj))

theorem fsum_strict (l : List α) (g h : α→Nat) (le : ∀ i∈l,g i≤h i)
    (j : α) (mem : j∈l) (lt : g j<h j) : fsum l g<fsum l h := by
  induction l with
  | nil => simp at mem
  | cons i l ih =>
    simp only [fsum,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|mem
    · exact Nat.add_lt_add_of_lt_of_le lt
        (fsum_mono _ _ _ (fun j hj=>le j (List.mem_cons_of_mem _ hj)))
    · exact Nat.add_lt_add_of_le_of_lt (le _ List.mem_cons_self)
        (ih (fun j hj=>le j (List.mem_cons_of_mem _ hj)) mem)

theorem nsum_mono (g h : Fin d→Nat) (le : ∀i,g i≤h i) :
    nsum g≤nsum h := fsum_mono _ _ _ (fun i _=>le i)

theorem nsum_strict (g h : Fin d→Nat) (le : ∀i,g i≤h i)
    (j : Fin d) (lt : g j<h j) :
    nsum g<nsum h := fsum_strict _ _ _ (fun i _=>le i) j (List.mem_finRange j) lt

theorem fsum_one_le (l : List α) (g : α→Nat) (i : α) (m : i∈l) :
    g i≤fsum l g := by
  induction l with
  | nil => simp at m
  | cons j l ih =>
    simp only [fsum,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|h
    · omega
    · have h' := ih h
      unfold fsum at h'; omega

theorem nsum_one_le (g : Fin d→Nat) (i : Fin d) : g i≤nsum g :=
  fsum_one_le _ _ _ (List.mem_finRange _)

theorem fsum_add (l : List α) (g h : α→Nat) :
    fsum l (fun i=>g i+h i)=fsum l g+fsum l h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [fsum,List.map_cons,List.sum_cons] at *
    omega

theorem fsum_mul (l : List α) (g : α→Nat) (k : Nat) :
    fsum l (fun i=>k*g i)=k*fsum l g := by
  induction l with
  | nil => simp [fsum]
  | cons i l ih =>
    simp only [fsum,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add]

theorem fsum_zero (l : List α) : fsum l (fun _=>0)=0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [fsum,List.map_cons,List.sum_cons,Nat.zero_add] at *
                   exact ih

theorem fsum_swap (l : List α) (r : List β) (g : α→β→Nat) :
    fsum l (fun i=>fsum r (g i))=fsum r (fun j=>fsum l (fun i=>g i j)) := by
  induction l with
  | nil =>
    change 0=fsum r (fun _=>0)
    rw [fsum_zero]
  | cons i l ih =>
    change fsum r (g i)+fsum l (fun i=>fsum r (g i))=
      fsum r (fun j=>g i j+fsum l (fun i=>g i j))
    rw [ih,fsum_add]

theorem nsum_mul (g : Fin d→Nat) (k : Nat) : nsum (fun i=>k*g i)=k*nsum g :=
  fsum_mul _ _ _

theorem nsum_swap (g : Fin d→Fin e→Nat) :
    nsum (fun i=>nsum (g i))=nsum (fun j=>nsum (fun i=>g i j)) :=
  fsum_swap _ _ _

def rowSum (A : Mat d e) (i : Fin d) : Nat := nsum (fun j=>mult A i j)

theorem row_then (A : Mat d e) (B : Mat e f) (i : Fin d) :
    rowSum (A.thenM B) i = nsum (fun j=>mult A i j * rowSum B j) := by
  unfold rowSum
  simp only [mul_sum]
  change nsum (fun k:Fin f=>nsum (fun j:Fin e=>mult A i j*mult B j k))=_
  rw [nsum_swap]
  simp only [nsum_mul]

theorem pow_add_eq (A : Mat d d) (m n : Nat) :
    A.pow (m+n)=(A.pow m).thenM (A.pow n) :=
  Mat.ext (funext fun x=>A.pow_add m n x)

theorem power_entry {A : Mat d d} {m n : Nat} (i j : Fin d) :
    mult (A.pow (m+n)) i j = nsum (fun k=>mult (A.pow m) i k * mult (A.pow n) k j) := by
  rw [pow_add_eq,mul_sum]
  rfl

theorem power_row (A : Mat d d) (m n : Nat) (i : Fin d) :
    rowSum (A.pow (m+n)) i=nsum (fun k=>mult (A.pow m) i k * rowSum (A.pow n) k) := by
  rw [pow_add_eq,row_then]

theorem pow_one_eq (A : Mat d d) : A.pow 1=A := Mat.ext (funext fun _=>rfl)

theorem multPow_mono {A B : Mat d d} (h : ∀i j,mult B i j≤mult A i j) :
    ∀n i j,mult (B.pow n) i j≤mult (A.pow n) i j := by
  intro n
  induction n with
  | zero=>intro i j; exact Nat.le_refl _
  | succ n ih =>
    intro i j
    rw [power_entry,power_entry]
    simp only [pow_one_eq]
    exact nsum_mono _ _ (fun k=>Nat.mul_le_mul (ih i k) (h k j))

abbrev remove (A : Mat d d) (o : Fin d) : Mat d d := HubReturnObstruction.deletion A o

theorem remove_le (A : Mat d d) (o i j : Fin d) :
    mult (remove A o) i j≤mult A i j := by
  rw [HubReturnObstruction.deletion_mult]
  split <;> omega

theorem remove_hub (A : Mat d d) (o i : Fin d) (n : Nat) (pos : 0<n) :
    mult ((remove A o).pow n) i o=0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le pos
  rw [Nat.add_comm 1 k,power_entry,pow_one_eq]
  have z : (fun t=>mult ((remove A o).pow k) i t * mult (remove A o) t o)=(fun _=>0) := by
    funext j
    rw [HubReturnObstruction.deletion_mult,if_pos (Or.inr rfl),Nat.mul_zero]
  rw [z]
  exact fsum_zero _

theorem double_strict (A : Mat d d) (o : Fin d) (p : Nat) (pp : 0<p)
    (pos : ∀i j,0<mult (A.pow p) i j) (i j : Fin d) :
    mult ((remove A o).pow (p+p)) i j<mult (A.pow (p+p)) i j := by
  rw [power_entry,power_entry]
  apply nsum_strict _ _ (j:=o)
  · exact fun k=>Nat.mul_le_mul (multPow_mono (remove_le A o) p i k)
      (multPow_mono (remove_le A o) p k j)
  · rw [remove_hub A o i p pp,Nat.zero_mul]
    exact Nat.mul_pos (pos i o) (pos o j)

theorem scaled_step (A B : Mat d d) (L K : Nat)
    (cmp : ∀i j,(K+1)*mult (B.pow L) i j≤K*mult (A.pow L) i j) :
    ∀n i j,(K+1)^n*mult (B.pow (L*n)) i j≤K^n*mult (A.pow (L*n)) i j := by
  intro n
  induction n with
  | zero=>intro i j; simp [Mat.pow]
  | succ n ih=>
    intro i j
    rw [Nat.mul_succ,power_entry,power_entry,←nsum_mul,←nsum_mul]
    apply nsum_mono
    intro k
    rw [Nat.pow_succ,Nat.pow_succ]
    have h := Nat.mul_le_mul (ih i k) (cmp k j)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem scaled_bernoulli (K n : Nat) (kp : 0<K) :
    (1+n)*K^n ≤ (K+1)^n*K := by
  -- The more useful estimate is (K+n)*K^n ≤ K*(K+1)^n.
  have stronger (n : Nat) : (K+n)*K^n ≤ (K+1)^n*K := by
    induction n with
    | zero=>simp
    | succ n ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      have h := Nat.mul_le_mul_right (K+1) ih
      have t : (K+(n+1))*(K^n*K) ≤ (K+n)*K^n*(K+1) := by
        have h' : (K+(n+1))*K≤(K+n)*(K+1) := by
          simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
          omega
        have t := Nat.mul_le_mul_right (K^n) h'
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
      have h'' := Nat.le_trans t h
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h''
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (stronger n)

theorem factor_large (K H : Nat) (kp : 0<K) : ∃n,0<n ∧ H*K^n < (K+1)^n := by
  let n:=H*K+1
  refine ⟨n,by unfold n;omega,?_⟩
  have t:=scaled_bernoulli K n kp
  have kpow:=Nat.pow_pos kp (n:=n)
  have f : H*K < 1+n := by unfold n;omega
  have strict := Nat.mul_lt_mul_of_pos_right f kpow
  have h := Nat.lt_of_lt_of_le strict t
  apply Nat.lt_of_mul_lt_mul_right (a:=K)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

/-- All full rows strictly exceed all deleted rows at one common
positive length. This stronger form avoids comparing rows of the deletion
by a primitivity assumption. -/
theorem row_gap (A : Mat d d) (o : Fin d) (prim : Primitive A)
    (branch : BridgeGrowth.Branching A) :
    ∃N M m : Nat, 0<N ∧ 0<M ∧ M<m ∧
      (∀i,rowSum ((remove A o).pow N) i≤M) ∧
      (∀i,m≤rowSum (A.pow N) i) := by
  obtain ⟨p,hp,pall⟩:=BridgeGrowth.powers_positive prim
  let L:=p+p
  let B:=remove A o
  let K:=1+nsum (fun i=>nsum (fun j=>mult (B.pow L) i j))
  have kp : 0<K := by unfold K;omega
  have bk (i j : Fin d) : mult (B.pow L) i j≤K := by
    have le1:=nsum_one_le (fun j=>mult (B.pow L) i j) j
    have le2:=nsum_one_le (fun i=>nsum (fun j=>mult (B.pow L) i j)) i
    unfold K; omega
  have cmp (i j : Fin d) : (K+1)*mult (B.pow L) i j≤K*mult (A.pow L) i j := by
    have s : mult (B.pow L) i j+1≤mult (A.pow L) i j :=
      double_strict A o p hp (pall p (by omega)) i j
    have le:=Nat.mul_le_mul_left K s
    rw [Nat.mul_add,Nat.mul_one] at le
    rw [Nat.add_mul,Nat.one_mul]
    have hb := bk i j
    exact Nat.le_trans (Nat.add_le_add_left hb _) le
  let H:=1+nsum (fun i=>nsum (fun j=>mult (B.pow p) i j))
  have bh (i j : Fin d) : mult (B.pow p) i j≤H := by
    have le1:=nsum_one_le (fun j=>mult (B.pow p) i j) j
    have le2:=nsum_one_le (fun i=>nsum (fun j=>mult (B.pow p) i j)) i
    unfold H; omega
  obtain ⟨n,np,big⟩:=factor_large K H kp
  let N:=p+L*n
  have np' : 0<N := by unfold N;omega
  have scale (i : Fin d) :
      (K+1)^n*rowSum (B.pow (L*n)) i≤K^n*rowSum (A.pow (L*n)) i := by
    unfold rowSum; rw [←nsum_mul,←nsum_mul]
    exact nsum_mono _ _ (scaled_step A B L K cmp n i)
  let S:=nsum (fun i=>rowSum (B.pow (L*n)) i)
  have left (i : Fin d) : (K+1)^n*S≤K^n*rowSum (A.pow N) i := by
    calc
      (K+1)^n*S=nsum (fun j=>(K+1)^n*rowSum (B.pow (L*n)) j) := by rw [nsum_mul]
      _≤nsum (fun j=>K^n*rowSum (A.pow (L*n)) j) := nsum_mono _ _ scale
      _=K^n*nsum (fun j=>rowSum (A.pow (L*n)) j) := nsum_mul _ _
      _≤K^n*rowSum (A.pow N) i := by
        apply Nat.mul_le_mul_left
        rw [power_row]
        exact nsum_mono _ _ (fun j=>Nat.le_mul_of_pos_left _ (pall p (by omega) i j))
  have right (i : Fin d) : rowSum (B.pow N) i≤H*S := by
    unfold N
    rw [power_row,←nsum_mul]
    exact nsum_mono _ _ (fun j=>Nat.mul_le_mul_right _ (bh i j))
  have lower (i : Fin d) : 1≤rowSum (A.pow N) i := by
    exact Nat.le_trans (pall N (by unfold N;omega) i i) (nsum_one_le _ i)
  have gap (i j : Fin d) : rowSum (B.pow N) i<rowSum (A.pow N) j := by
    by_cases zero : S=0
    · have h:=right i
      rw [zero,Nat.mul_zero] at h
      have h':=lower j; omega
    · have r:=Nat.mul_lt_mul_of_pos_right big (show 0<S by omega)
      have t:=Nat.lt_of_lt_of_le r (left j)
      have t' : H*S<rowSum (A.pow N) j := by
        apply Nat.lt_of_mul_lt_mul_left (a:=K^n)
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using t
      exact Nat.lt_of_le_of_lt (right i) t'
  -- Extract the maximum of the finite list of deleted row counts.
  let l:=(List.finRange d).map (fun i=>rowSum (B.pow N) i)
  have max_exists (k : List Nat) : ∃x, (∀y∈k,y≤x) ∧ (x=0∨x∈k) := by
    induction k with
    | nil=>exact ⟨0,by simp,Or.inl rfl⟩
    | cons a k ih =>
      obtain ⟨x,hx,xm⟩:=ih
      by_cases h : a≤x
      · refine ⟨x,?_,?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
          · exact h
          · exact hx _ hy
        · exact xm.imp_right (List.mem_cons_of_mem _)
      · refine ⟨a,?_,Or.inr List.mem_cons_self⟩
        intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · have q:=hx y hy;omega
  obtain ⟨x,hx,xm⟩:=max_exists l
  have xlt (j : Fin d) : x < rowSum (A.pow N) j := by
    rcases xm with rfl|xm
    · exact lower j
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp xm
      exact gap i j
  -- If the deletion is nilpotent, use a later length with full row
  -- sums at least two. For this branch the row comparison is automatic.
  by_cases xp : 0<x
  · exact ⟨N,x,x+1,np',xp,by omega,fun i=>hx _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩),xlt⟩
  · have x0 : x=0:=by omega
    have z (i : Fin d) : rowSum (B.pow N) i=0 := by
      have hz:=hx _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
      change rowSum (B.pow N) i≤x at hz;omega
    obtain ⟨q,hq⟩:=BridgeGrowth.powers_large prim branch 2
    let J:=q+N
    refine ⟨J,1,2,by unfold J;omega,by omega,by omega,?_,?_⟩
    · intro i
      have eq : rowSum (B.pow J) i=0 := by
        unfold J
        rw [power_row]
        simp only [z,Nat.mul_zero]
        exact fsum_zero _
      rw [eq];omega
    · intro i; exact Nat.le_trans (hq J (by unfold J;omega) i i) (nsum_one_le _ i)

#print axioms row_gap
end SFTDimension.RestrictedPowerGap
