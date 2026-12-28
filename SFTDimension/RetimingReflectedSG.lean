import SFTDimension.SGComposition

/-! Reflection of time reverses every orbital phase while leaving
the permutation of orbits unchanged.  The signed cost, including
the dyadic sign carry, is reversed modulo the period. -/
namespace SFTDimension.Periodic

variable {m n : Nat}

/-- The periodic-coordinate action in reflected phase coordinates.
Every orbit representative is itself reflected, so the turn is
negated, while the label permutation is unchanged. -/
def reflectedAction (p : Perm (Points m n)) (hp : Commutes p) :
    Perm (Points m n) :=
  if h : 0<n then assemble (induced p hp h)
    (fun i=>n-(p.act (atZero h i)).2.val) n else p

theorem reflectedAction_commutes (p : Perm (Points m n)) (hp : Commutes p) :
    Commutes (reflectedAction p hp) := by
  unfold reflectedAction
  split
  · exact assemble_commutes _ _ _
  · exact hp

theorem reflectedAction_sign (p : Perm (Points m n)) (hp : Commutes p) :
    sign (reflectedAction p hp)=sign p := by
  by_cases h : 0<n
  · simp [sign,reflectedAction,h,assemble,induced,atZero]
  · simp [reflectedAction,h]

/-- The involution which negates the phase in each finite orbit. -/
def reversePhase (x : Points m n) : Points m n :=
  (x.1,⟨(n-x.2.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt x.2.isLt)⟩)

private theorem reversePhase_formula {n t r : Nat} (tn : t<n) (rn : r<n) :
    (n-(((n-t)%n+r)%n))%n=(t+(n-r))%n := by
  by_cases tz:t=0
  · subst t; simp; rw [Nat.mod_eq_of_lt rn]
  have lt : n-t<n := by omega
  rw [Nat.mod_eq_of_lt lt]
  by_cases rt:r<t
  · rw [Nat.mod_eq_of_lt (by omega : n-t+r<n)]
    rw [Nat.mod_eq_of_lt (by omega : n-(n-t+r)<n)]
    rw [Nat.mod_eq_sub_mod (by omega : n≤t+(n-r)),Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases eq:r=t
    · subst r
      rw [show n-t+t=n by omega,Nat.mod_self,Nat.sub_zero,Nat.mod_self]
      rw [show t+(n-t)=n by omega,Nat.mod_self]
    · have h : (n-t+r)%n=n-t+r-n := by
        rw [Nat.mod_eq_sub_mod (by omega : n≤n-t+r),Nat.mod_eq_of_lt (by omega)]
      rw [h,Nat.mod_eq_of_lt (by omega : n-(n-t+r-n)<n),Nat.mod_eq_of_lt (by omega : t+(n-r)<n)]
      omega

theorem reflectedAction_is_reversePhase (p : Perm (Points m n)) (hp : Commutes p)
    (x : Points m n) :
    (reflectedAction p hp).act x = reversePhase (p.act (reversePhase x)) := by
  have hn : 0<n := Nat.zero_lt_of_lt x.2.isLt
  unfold reflectedAction
  rw [dif_pos hn,coordinates p hp hn (reversePhase x)]
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change (x.2.val+(n-(p.act (atZero hn x.1)).2.val))%n=
      (n-(((n-x.2.val)%n+(p.act (atZero hn x.1)).2.val)%n))%n
    exact (reversePhase_formula x.2.isLt (p.act (atZero hn x.1)).2.isLt).symm

private theorem prefix_sum_zero (f g : Nat→Nat) (k n : Nat)
    (h : ∀ i,i<k→(f i+g i)%n=0) :
    (sumFirst f k+sumFirst g k)%n=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [sumFirst,sumFirst,show sumFirst f k+f k+(sumFirst g k+g k)=
      (sumFirst f k+sumFirst g k)+(f k+g k) by omega,Nat.add_mod,
      ih (fun i hi=>h i (by omega)),h k (by omega),Nat.add_zero,Nat.zero_mod]

theorem reflectedAction_gyration (p : Perm (Points m n)) (hp : Commutes p) :
    (gyration (reflectedAction p hp)+gyration p)%n=0 := by
  by_cases h : 0<n
  · unfold gyration phaseSum
    rw [dif_pos h,dif_pos h,Nat.mod_add_mod,Nat.add_mod_mod]
    apply prefix_sum_zero
    intro i hi
    simp only [extend,hi,dite_true,reflectedAction,h,assemble,advance,atZero,Nat.zero_add]
    let t := (p.act (atZero h ⟨i,hi⟩)).2.val
    have le : t≤n := Nat.le_of_lt (p.act (atZero h ⟨i,hi⟩)).2.isLt
    change ((n-t)%n+t)%n=0
    rw [Nat.mod_add_mod,Nat.sub_add_cancel le,Nat.mod_self]
  · have e:n=0 := by omega
    subst n
    simp [gyration,phaseSum]

theorem reflectedAction_sg {a : Nat→Nat} (p : System a)
    (hp : ∀j,Commutes (p j)) (n : Nat) :
    (sg (fun j=>reflectedAction (p j) (hp j)) n+sg p n)%n=0 := by
  unfold sg
  have eq : (fun j=>sign (reflectedAction (p j) (hp j)))=fun j=>sign (p j) :=
    funext (fun j=>reflectedAction_sign (p j) (hp j))
  rw [eq,Nat.mod_add_mod,Nat.add_mod_mod]
  let b := carry (fun j=>sign (p j)) n
  change (gyration (reflectedAction (p n) (hp n))+offset n b+(gyration (p n)+offset n b))%n=0
  rw [show gyration (reflectedAction (p n) (hp n))+offset n b+(gyration (p n)+offset n b)=
     (gyration (reflectedAction (p n) (hp n))+gyration (p n))+(offset n b+offset n b) by omega,
    Nat.add_mod,reflectedAction_gyration]
  have z : (offset n b+offset n b)%n=0 := by
    by_cases ne : n%2=0
    · unfold offset
      split
      · have e : n/2+n/2=n := by omega
        rw [e,Nat.mod_self]
      · simp
    · have bf : b=false := by
        unfold b; rw [carry,if_neg (by omega : n≠0),if_neg ne]
      rw [bf]; simp [offset]
  rw [z,Nat.add_zero,Nat.zero_mod]

#print axioms reflectedAction_is_reversePhase
#print axioms reflectedAction_gyration
#print axioms reflectedAction_sg
end SFTDimension.Periodic
