import SFTDimension.HubSyntax

/-!
## Number of recursive syntax visits on arbitrary bit strings

The metric charges one visit per attempted parse of a circuit node,
including exhausted fuel or a failed tag. A failed parse stops before
trying any later sibling. A successful child pays for every visit from
the prefix it consumed.
-/

namespace SFTDimension.Hub.Succinct.Bits

theorem field_used {w n : Nat} {xs ys : List Bool}
    (h : takeField w xs = some (n,ys)) : w + ys.length = xs.length := by
  induction w generalizing n xs with
  | zero =>
    simp [takeField] at h
    rw [h.2,Nat.zero_add]
  | succ w ih =>
    cases xs with
    | nil => simp [takeField] at h
    | cons x xs =>
      cases e : takeField w xs with
      | none => simp [takeField,e] at h
      | some z =>
        obtain ⟨k,ts⟩ := z
        simp [takeField,e] at h
        rw [h.2] at e
        have := ih e
        simp only [List.length_cons]
        omega

private def Paid (xs : List Bool) (res : Option (Circuit × List Bool)) (k : Nat) : Prop :=
  match res with
  | none => 4*k ≤ xs.length+4
  | some (t,ys) => 4*k + ys.length ≤ xs.length ∧ k = t.nodes

private abbrev Parser := List Bool → Option (Circuit × List Bool)
private abbrev Count := List Bool → Nat

def twoVisits (parse : List Bool → Option (Circuit × List Bool))
    (cost : List Bool → Nat) (xs : List Bool) :=
  cost xs + match parse xs with
    | none => 0
    | some (_,ys) => cost ys

def threeVisits (parse : List Bool → Option (Circuit × List Bool))
    (cost : List Bool → Nat) (xs : List Bool) :=
  cost xs + match parse xs with
    | none => 0
    | some (_,ys) => twoVisits parse cost ys

def opVisits (parse : List Bool → Option (Circuit × List Bool))
    (cost : List Bool → Nat) : Nat → List Bool → Nat
  | 3, ys | 4, ys | 5, ys | 6, ys | 7, ys => twoVisits parse cost ys
  | 8, ys | 9, ys => threeVisits parse cost ys
  | _, _ => 0

def visits (b : Nat) : Nat → List Bool → Nat
  | 0, _ => 1
  | fuel+1, xs =>
    1 + match takeField 4 xs with
      | none => 0
      | some (tag,ys) => opVisits (readTree b fuel) (visits b fuel) tag ys

private theorem two_paid {p : Parser} {c : Count}
    (ih : ∀ t, Paid t (p t) (c t)) {xs ys : List Bool} (len : 4 + ys.length = xs.length)
    (op : Circuit → Circuit → Circuit)
    (nodes : ∀ x y, (op x y).nodes = x.nodes + y.nodes + 1) :
    Paid xs (twoArgs p op ys) (1 + twoVisits p c ys) := by
  have y := ih ys
  cases e : p ys with
  | none => simp [Paid,twoArgs,twoVisits,e] at y ⊢; omega
  | some a =>
    obtain ⟨u,zs⟩ := a
    have z := ih zs
    cases f : p zs with
    | none => simp [Paid,twoArgs,twoVisits,e,f] at y z ⊢; omega
    | some b =>
      obtain ⟨v,ws⟩ := b
      simp [Paid,twoArgs,twoVisits,e,f,nodes] at y z ⊢
      omega

private theorem three_paid {p : Parser} {c : Count}
    (ih : ∀ t, Paid t (p t) (c t)) {xs ys : List Bool} (len : 4 + ys.length = xs.length)
    (op : Circuit → Circuit → Circuit → Circuit)
    (nodes : ∀ x y z, (op x y z).nodes = x.nodes + y.nodes + z.nodes + 1) :
    Paid xs (threeArgs p op ys) (1 + threeVisits p c ys) := by
  have y := ih ys
  cases e : p ys with
  | none => simp [Paid,threeArgs,threeVisits,e] at y ⊢; omega
  | some a =>
    obtain ⟨u,zs⟩ := a
    have z := ih zs
    cases f : p zs with
    | none => simp [Paid,threeArgs,twoArgs,threeVisits,twoVisits,e,f] at y z ⊢; omega
    | some b =>
      obtain ⟨v,ws⟩ := b
      have w := ih ws
      cases g : p ws with
      | none =>
        simp [Paid,threeArgs,twoArgs,threeVisits,twoVisits,e,f,g] at y z w ⊢
        rw [←Nat.add_assoc,←Nat.add_assoc]
        omega
      | some d =>
        obtain ⟨r,rs⟩ := d
        simp [Paid,threeArgs,twoArgs,threeVisits,twoVisits,e,f,g,nodes] at y z w ⊢
        rw [←Nat.add_assoc,←Nat.add_assoc]
        omega

private theorem op_paid {p : Parser} {c : Count}
    (ih : ∀ t, Paid t (p t) (c t)) {xs ys : List Bool} (len : 4 + ys.length = xs.length)
    (b tag : Nat) :
    Paid xs (readOp b p tag ys) (1 + opVisits p c tag ys) := by
  match tag with
  | 0 | 1 => simp [readOp,opVisits,Paid,Circuit.nodes]; omega
  | 2 =>
    cases h : takeField b ys with
    | none => simp [readOp,opVisits,Paid,h]
    | some a =>
      obtain ⟨k,zs⟩ := a
      have := field_used h
      simp [readOp,opVisits,Paid,Circuit.nodes,h]
      omega
  | 3 => exact two_paid ih len .eq (by intros; rfl)
  | 4 => exact two_paid ih len .lt (by intros; rfl)
  | 5 => exact two_paid ih len .sub (by intros; rfl)
  | 6 => exact two_paid ih len .quot (by intros; rfl)
  | 7 => exact two_paid ih len .rem (by intros; rfl)
  | 8 => exact three_paid ih len .mux (by intros; rfl)
  | 9 => exact three_paid ih len .call (by intros; rfl)
  | _+10 => simp [readOp,opVisits,Paid]

private theorem paid (b fuel : Nat) (xs : List Bool) :
    Paid xs (readTree b fuel xs) (visits b fuel xs) := by
  induction fuel generalizing xs with
  | zero => simp [readTree,visits,Paid]
  | succ fuel ih =>
    rw [readTree,visits]
    cases h : takeField 4 xs with
    | none => simp [Paid]
    | some r =>
      obtain ⟨tag,ys⟩ := r
      exact op_paid ih (field_used h) b tag

theorem visits_success {b fuel : Nat} {xs ys : List Bool} {t : Circuit}
    (h : readTree b fuel xs = some (t,ys)) :
    4 * visits b fuel xs + ys.length ≤ xs.length ∧ visits b fuel xs = t.nodes := by
  have p := paid b fuel xs
  rw [h] at p
  exact p

theorem visits_sharp (b fuel : Nat) (xs : List Bool) :
    4 * visits b fuel xs ≤ xs.length + 4 := by
  have p := paid b fuel xs
  cases h : readTree b fuel xs with
  | none => rw [h] at p; exact p
  | some a =>
    obtain ⟨t,ys⟩ := a
    have := (visits_success h).1
    omega

theorem visits_bound (b fuel : Nat) (xs : List Bool) :
    visits b fuel xs ≤ xs.length + 1 := by
  have := visits_sharp b fuel xs
  omega

end SFTDimension.Hub.Succinct.Bits
