import SFTDimension.HubParseCost
import SFTDimension.HubBitCost

/-!
# A binary language for conjugacy of succinct mixing SFTs

A header gives the unary address width b, the (b+1)-bit order and
the b-bit vertex. Two prefix expression trees follow. Fields are
little-endian. The decoder rejects trailing data, invalid vertices
and noncanonical encodings. Graph validity is checked by decideHub.
-/
namespace SFTDimension.Hub.Succinct.Bits
open Tape

def encode (X : Instance) : List Bool :=
  unary X.b ++ (field (X.b+1) X.d ++ (field X.b X.v.val ++
    (tree X.b X.first ++ tree X.b X.second)))

theorem length_bounds (X : Instance) :
    X.size ≤ (encode X).length ∧ (encode X).length ≤ budget X := by
  obtain ⟨a,b⟩ := tree_length X.b X.first
  obtain ⟨c,d⟩ := tree_length X.b X.second
  simp only [encode,List.length_append,field_length,unary_length,Instance.size,budget,Nat.mul_add]
  omega

def parse (xs : List Bool) : Option Instance := do
  let (b,t) ← takeUnary xs
  let (d,u) ← takeField (b+1) t
  let (v,p) ← takeField b u
  if h : v < d then
    let (a,q) ← readTree b xs.length p
    let (c,r) ← readTree b xs.length q
    if r.isEmpty then some ⟨d,⟨v,h⟩,b,a,c⟩ else none
  else none

private theorem last_tree (b fuel : Nat) (C : Circuit) (hc : C.fits (2^b)) (h : C.nodes ≤ fuel) :
    readTree b fuel (tree b C) = some (C,[]) := by
  simpa only [List.append_nil] using read_tree b fuel C [] hc h

theorem parse_encode (X : Instance) (v : X.Valid) : parse (encode X) = some X := by
  obtain ⟨_,hd,hf,hg,_⟩ := v
  have dv := X.v.isLt
  have d : X.d < 2^(X.b+1) :=
    Nat.lt_of_le_of_lt hd (Nat.pow_lt_pow_right (by decide) (by omega))
  have i : X.v.val < 2^X.b := Nat.lt_of_lt_of_le dv hd
  have size := (length_bounds X).1
  unfold Instance.size at size
  have f := read_tree X.b (encode X).length X.first (tree X.b X.second) hf (by omega)
  have g := last_tree X.b (encode X).length X.second hg (by omega)
  unfold encode at f g
  simp only [parse,encode,read_unary,read_field _ _ _ d,read_field _ _ _ i,
    bind,Option.bind,dif_pos dv,f,g]
  <;> rfl

def decode (xs : List Bool) : Option Instance :=
  match parse xs with
  | none => none
  | some X => if encode X = xs then some X else none

theorem roundtrip (X : Instance) (h : X.Valid) : decode (encode X) = some X := by
  simp [decode,parse_encode X h]

theorem canonical {xs : List Bool} {X : Instance} (h : decode xs = some X) :
    encode X = xs := by
  unfold decode at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

theorem injective {X Y : Instance} (h : X.Valid) (k : Y.Valid) (e : encode X = encode Y) :
    X = Y := Option.some.inj ((roundtrip X h).symm.trans ((congrArg decode e).trans (roundtrip Y k)))

def language (xs : List Bool) : Prop :=
  ∃ X : Instance, X.Valid ∧ X.Yes ∧ encode X = xs

def decideBits (xs : List Bool) : Bool :=
  match decode xs with
  | none => false
  | some X => decideHub X

theorem correct (xs : List Bool) : decideBits xs = true ↔ language xs := by
  constructor
  · intro yes
    unfold decideBits at yes
    cases e : decode xs with
    | none => simp [e] at yes
    | some X =>
      rw [e] at yes
      obtain ⟨h,k⟩ := (decideHub_iff X).mp yes
      exact ⟨X,h,k,canonical e⟩
  · rintro ⟨X,v,h,rfl⟩
    simp [decideBits,roundtrip X v,decideHub_iff,v,h]

theorem strong_iff (xs : List Bool) :
    decideBits xs = true ↔ ∃ X : Instance, X.Valid ∧
      Strong (graph X.d X.first) (graph X.d X.second) ∧ encode X = xs := by
  rw [correct]
  constructor
  · rintro ⟨X,v,h,rfl⟩
    exact ⟨X,v,(X.strong v).mp h,rfl⟩
  · rintro ⟨X,v,h,rfl⟩
    exact ⟨X,v,(X.strong v).mpr h,rfl⟩

private theorem unary_used {xs ys : List Bool} {n : Nat}
    (h : takeUnary xs = some (n,ys)) : n+1+ys.length = xs.length := by
  induction xs generalizing n with
  | nil => simp [takeUnary] at h
  | cons a xs ih =>
    cases a with
    | false => simp [takeUnary] at h; simp [h.1.symm,h.2,Nat.add_comm]
    | true =>
      cases e : takeUnary xs with
      | none => simp [takeUnary,e] at h
      | some z =>
        obtain ⟨k,ts⟩ := z
        simp [takeUnary,e] at h
        rw [h.2] at e
        have := ih e
        simp only [List.length_cons]
        omega

/-- Count exactly the attempted recursive circuit nodes in the parser.
An unsuccessful first tree prevents the second traversal. -/
def attempts (xs : List Bool) : Nat :=
  match takeUnary xs with
  | none => 0
  | some (b,t) =>
    match takeField (b+1) t with
    | none => 0
    | some (d,u) =>
      match takeField b u with
      | none => 0
      | some (v,p) =>
        if v < d then twoVisits (readTree b xs.length) (visits b xs.length) p else 0

theorem attempts_bound (xs : List Bool) :
    4 * attempts xs ≤ xs.length + 4 := by
  unfold attempts
  split
  · omega
  next b t e =>
    have := unary_used e
    split
    · omega
    next d u f =>
      have := field_used f
      split
      · omega
      next v p g =>
        have := field_used g
        split
        · unfold twoVisits
          split
          · have := visits_sharp b xs.length p
            omega
          next a q h =>
            have := (visits_success h).1
            have := visits_sharp b xs.length q
            omega
        · omega


/-- Count the optional clock as well as the packed comparison state and
the adjacency interpreter. Parsing and printing use separate traversals. -/
def Budgeted (xs : List Bool) : Prop :=
  4 * attempts xs ≤ xs.length + 4 ∧
  ∀ X, decode xs = some X → Upper X ∧
    storage X + (Clock.exponent X.b + 1) ≤ (18*xs.length+50)*(2*xs.length+5)

theorem bounded (xs : List Bool) : Budgeted xs := by
  refine ⟨attempts_bound xs,?_⟩
  intro X e
  have h := (length_bounds X).1
  rw [canonical e] at h
  exact ⟨upper X,workspace X xs.length h⟩

def reduce (R : Recognizer) (x : List Bool) := encode (R.output x)

/-- Output bits, assembly schedule, forward pass, and fixed contexts. -/
def Generates (L : List Bool → Prop) (R : Recognizer) : Prop :=
  Reduction L R ∧
  ∀ x, decode (reduce R x) = some (R.output x) ∧
    (reduce R x).length + (Generator.tableTicks R).val x.length + x.length + 320 ≤
      (printBound R).val x.length ∧
    (decideBits (reduce R x) = true ↔ L x)

theorem hard (L : List Bool → Prop) (p : PolynomialSpace L) :
    ∃ R : Recognizer, Generates L R := by
  obtain ⟨R,g,k⟩ := uniform_reduction L p
  refine ⟨R,g,fun x => ?_⟩
  have r : decode (reduce R x) = some (R.output x) := roundtrip _ (R.output_valid x)
  refine ⟨r,?_,?_⟩
  · have le := (length_bounds (R.output x)).2
    have pb := print_bound R x
    unfold reduce
    omega
  · rw [decideBits,r]
    exact (k x).2

/-- Binary input, with unconditional rejection of malformed descriptions.
The constructor bounds and storage bounds refer to the explicit machines.
They do not measure the runtime of the Lean evaluator. -/
theorem complete :
    (∀ xs, (decideBits xs = true ↔ language xs) ∧ Budgeted xs) ∧
    (∀ L : List Bool → Prop, PolynomialSpace L → ∃ R : Recognizer, Generates L R) :=
  ⟨fun xs => ⟨correct xs,bounded xs⟩,hard⟩

end SFTDimension.Hub.Succinct.Bits
