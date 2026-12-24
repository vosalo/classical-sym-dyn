import SFTDimension.LayerSymbol

/-!
# Finite mixed-edge shortening

Two rows of a mesh are joined by diagonal words from vertex i on
the new row to vertex i+1 on the old row. A sweep changes at most two
edges at once. Its algebraic certificate is independent of every cutoff.
The alphabet can be the subtype of labels satisfying a fixed delay
and norm bound. No topology or regularity of rounding is used here.
-/
namespace SFTDimension.LoopShortening
open LayerSymbol LayerSymbol.Laws

abbrev Word (A : Type) := List (A × Bool)
variable {A G H : Type} [Mul G] [One G] [Inv G] [Laws G]
    [Mul H] [One H] [Inv H] [Laws H]
    {B n i k m : Nat} {ρ : A → G} {x y z : Word A}

def letter (ρ : A → G) (a : A × Bool) : G := if a.2 then (ρ a.1)⁻¹ else ρ a.1

def read (ρ : A → G) : Word A → G
  | [] => 1
  | a::w => letter ρ a * read ρ w

def rev (w : Word A) : Word A := (w.map (fun a => (a.1,!a.2))).reverse

@[simp] theorem rev_length (w : Word A) : (rev w).length = w.length := by simp [rev]

theorem read_append (ρ : A → G) (u v : Word A) :
    read ρ (u ++ v) = read ρ u * read ρ v := by
  induction u with
  | nil => exact (one_mul _).symm
  | cons a u ih => rw [List.cons_append,read,ih,read,assoc]

theorem read_rev (ρ : A → G) (u : Word A) : read ρ (rev u) = (read ρ u)⁻¹ := by
  induction u with
  | nil => exact inv_unique (one_mul _)
  | cons a u ih =>
    have e : letter ρ (a.1,!a.2) = (letter ρ a)⁻¹ := by
      cases a with | mk x b => cases b <;> simp [letter,inv_inv]
    rw [show rev (a::u) = rev u ++ [(a.1,!a.2)] by simp [rev],
      read_append,ih,read,e,read,mul_one,read]
    apply inv_unique
    rw [assoc,← assoc (letter ρ a)⁻¹,left_inv,one_mul,left_inv]

private theorem leftCancel {a b c : G} (h : a*b = a*c) : b = c := by
  have t := congrArg (fun x => a⁻¹*x) h
  simp only [←assoc,left_inv,one_mul] at t
  exact t

/-- Deformation counts the number of short replacements. Only the exact
series evaluation is constrained. Cutoff evaluations are arbitrary. -/
inductive Deform (ρ : A → G) (B : Nat) : Word A → Word A → Nat → Prop where
  | refl (u : Word A) : Deform ρ B u u 0
  | localEq (p s : Word A) {u v : Word A} (len : u.length + v.length ≤ 4*B)
      (eq : read ρ u = read ρ v) : Deform ρ B (p ++ (u ++ s)) (p ++ (v ++ s)) 1
  | trans {x y z : Word A} {m n} :
      Deform ρ B x y m → Deform ρ B y z n → Deform ρ B x z (m+n)

omit [Laws G] in
theorem Deform.pre (d : Deform ρ B x y n) (l : Word A) :
    Deform ρ B (l++x) (l++y) n := by
  induction d with
  | refl => exact .refl _
  | localEq p s h e => simpa only [List.append_assoc] using
      (Deform.localEq (B:=B) (l++p) s h e)
  | trans _ _ i j => exact i.trans j

def route (w : Nat → Word A) (i : Nat) : Nat → Word A
  | 0 => []
  | n+1 => w i ++ route w (i+1) n

def Row (ρ : A → G) (B n : Nat) (v : Nat → G) (w : Nat → Word A) :=
  ∀ i, i < n → (w i).length ≤ B ∧ v i * read ρ (w i) = v (i+1)

def Cross (ρ : A → G) (B n : Nat) (v u : Nat → G) :=
  ∀ i, 0 < i → i < n → ∃ c : Word A, c.length ≤ B ∧ v i * read ρ c = u (i+1)

variable {u v : Nat → G} {f g : Nat → Word A}

/-- The first edge of the unswept suffix starts on the new row and
finishes on the old row. Only the next diagonal needs to be chosen. -/
private theorem sweep (old : Row ρ B n u f) (new : Row ρ B n v g)
    (last : u n = v n) (mix : Cross ρ B n v u)
    (k i : Nat) (len : i+k+1=n) (c : Word A) (small : c.length ≤ B)
    (join : v i * read ρ c = u (i+1)) :
    Deform ρ B (c ++ route f (i+1) k) (route g i (k+1)) (k+1) := by
  induction k generalizing i c with
  | zero =>
    obtain ⟨l,e⟩ := new i (by omega)
    have h : read ρ c = read ρ (g i) := by
      apply leftCancel (a:=v i)
      rw [join,e,show i+1=n by omega,last]
    exact .localEq [] [] (by omega) h
  | succ k ih =>
    obtain ⟨a,p⟩ := old (i+1) (by omega)
    obtain ⟨b,r⟩ := new i (by omega)
    obtain ⟨d,l,q⟩ := mix (i+1) (by omega) (by omega)
    have e : read ρ (c ++ f (i+1)) = read ρ (g i ++ d) := by
      apply leftCancel (a:=v i)
      rw [read_append,read_append,←assoc,join,p,←assoc,r,q]
    have first := Deform.localEq (B:=B) [] (route f (i+2) k)
      (by rw [List.length_append,List.length_append]; omega) e
    simp only [List.nil_append,List.append_assoc] at first
    have tail := (ih (i+1) (by omega) d l q).pre (g i)
    have h := first.trans tail
    rw [Nat.add_comm 1 (k+1)] at h
    exact h

theorem strip (old : Row ρ B n u f) (new : Row ρ B n v g)
    (start : u 0 = v 0) (last : u n = v n) (mix : Cross ρ B n v u) :
    Deform ρ B (route f 0 n) (route g 0 n) n := by
  cases n with
  | zero => exact .refl _
  | succ n =>
    obtain ⟨a,e⟩ := old 0 (by omega)
    rw [start] at e
    exact sweep old new last mix n 0 (by omega) (f 0) a e

/-- The nonzero rows can be chosen independently, in any manner. -/
theorem mesh {V : Nat → Nat → G} {w : Nat → Nat → Word A}
    (rows : ∀ t, t ≤ m → Row ρ B n (V t) (w t))
    (start : ∀ t, t < m → V t 0 = V (t+1) 0)
    (last : ∀ t, t < m → V t n = V (t+1) n)
    (mix : ∀ t, t < m → Cross ρ B n (V (t+1)) (V t)) :
    Deform ρ B (route (w 0) 0 n) (route (w m) 0 n) (m*n) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact .refl _
  | succ m ih =>
    rw [Nat.succ_mul]
    exact (ih (fun t h => rows t (by omega)) (fun t h => start t (by omega))
      (fun t h => last t (by omega)) (fun t h => mix t (by omega))).trans
      (strip (rows _ (by omega)) (rows _ (by omega)) (start m (by omega))
        (last m (by omega)) (mix m (by omega)))

omit [Laws G] in
/-- Horizontal labels need be supplied only at the two ends of the mesh.
At interior rows existence of each short edge separately suffices. -/
private theorem choose_row {v : Nat → G}
    (all : ∀ i, i < n → ∃ x : Word A, x.length ≤ B ∧ v i * read ρ x = v (i+1)) :
    ∃ w, Row ρ B n v w := by
  induction n with
  | zero => exact ⟨fun _ => [],fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨w,p⟩ := ih (fun i l => all i (by omega))
    obtain ⟨x,h⟩ := all n (by omega)
    refine ⟨fun i => if i = n then x else w i,?_⟩
    intro i hi
    by_cases e : i = n
    · subst i; simpa using h
    · simpa only [e,if_false] using p i (by omega)

theorem contract {V : Nat → Nat → G} (hm : 0 < m)
    (zero : ∀ i, i ≤ n → V 0 i = 1)
    (start : ∀ t, t < m → V t 0 = V (t+1) 0)
    (last : ∀ t, t < m → V t n = V (t+1) n)
    (flat : ∀ t, 0 < t → t < m → ∀ i, i < n →
      ∃ x : Word A, x.length ≤ B ∧ V t i * read ρ x = V t (i+1))
    (mix : ∀ t, t < m → Cross ρ B n (V (t+1)) (V t))
    (top : Row ρ B n (V m) g) :
    Deform ρ B [] (route g 0 n) (m*n) := by
  induction m generalizing g with
  | zero => omega
  | succ m ih =>
    rw [Nat.succ_mul]
    cases m with
    | zero =>
      have bot : Row ρ B n (V 0) (fun _ => []) := by
        intro i hi
        exact ⟨Nat.zero_le _,by rw [read,mul_one,zero i (by omega),zero (i+1) hi]⟩
      have empty (i k : Nat) : route (A:=A) (fun _ => []) i k = [] := by
        induction k generalizing i with
        | zero => rfl
        | succ k h => rw [route,h,List.nil_append]
      have h := strip bot top (start 0 hm) (last 0 hm) (mix 0 hm)
      rw [empty] at h
      rw [Nat.zero_mul,Nat.zero_add]
      exact h
    | succ m =>
      obtain ⟨w,h⟩ := choose_row (flat (m+1) (by omega) (by omega))
      exact (ih (by omega) (fun t a => start t (by omega)) (fun t a => last t (by omega))
        (fun t a b => flat t a (by omega)) (fun t a => mix t (by omega)) h).trans
        (strip h top (start _ (by omega)) (last _ (by omega)) (mix _ (by omega)))

structure Patch (A : Type) where
  pre : Word A
  body : Word A

def Patch.word (p : Patch A) : Word A := p.pre ++ (p.body ++ rev p.pre)
def Patch.Short (ρ : A → G) (B : Nat) (p : Patch A) :=
  p.body.length ≤ 4*B ∧ read ρ p.body = 1

def emit (t : List (Patch A)) : Word A := t.flatMap Patch.word

private theorem turn (p u v s : Word A) (τ : A → H) :
    read τ (p ++ (v ++ s)) =
      read τ (Patch.word ⟨p,v ++ rev u⟩) * read τ (p ++ (u ++ s)) := by
  simp only [Patch.word, read_append, read_rev]
  rw [assoc (read τ p) _ (read τ p * _),assoc _ (read τ p)⁻¹,
    ←assoc (read τ p)⁻¹,left_inv,one_mul,assoc _ (read τ u)⁻¹,
    ←assoc (read τ u)⁻¹,left_inv,one_mul]

/-- One finite certificate works simultaneously for *all* letter
evaluations in *all* groups, with the original conjugating prefixes.
The short bodies need only be identities for the exact evaluation. -/
theorem Deform.factor (d : Deform ρ B x y n) :
    ∃ t : List (Patch A), t.length = n ∧ (∀ p ∈ t, p.Short ρ B) ∧
      ∀ (H : Type) [Mul H] [One H] [Inv H] [Laws H] (τ : A → H),
        read τ y = read τ (emit t) * read τ x := by
  induction d with
  | refl x =>
    refine ⟨[],rfl,by simp,?_⟩
    intro H _ _ _ _ τ
    exact (one_mul _).symm
  | @localEq p s u v len e =>
    refine ⟨[⟨p,v ++ rev u⟩],rfl,?_,?_⟩
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨by rw [List.length_append,rev_length]; omega,
        by rw [read_append,read_rev,e,right_inv]⟩
    · intro H _ _ _ _ τ
      simpa only [emit,List.flatMap_cons,List.flatMap_nil,List.append_nil] using turn p u v s τ
  | trans _ _ i j =>
    obtain ⟨t,a,b,c⟩ := i
    obtain ⟨u,f,g,h⟩ := j
    refine ⟨u++t,by rw [List.length_append,a,f,Nat.add_comm],?_,?_⟩
    · intro p v
      exact (List.mem_append.mp v).elim (g p) (b p)
    · intro H _ _ _ _ τ
      rw [h H τ,c H τ,show emit (u++t) = emit u ++ emit t from List.flatMap_append ..,
        read_append,assoc]

/-- N can be any set of indices, for instance all truncation levels.
No multiplicativity of a map on the *values* of words is required. -/
def cuts {N : Type} (τ : N → A → H) (w : Word A) := fun i => read (τ i) w

variable {N : Type}

structure Stable (ρ : A → G) (B : Nat) (τ : N → A → H) (Good : (N → H) → Prop) : Prop where
  empty : Good (fun _ => 1)
  mul : ∀ {u v}, Good u → Good v → Good (fun i => u i * v i)
  short : ∀ w : Word A, w.length ≤ 4*B → read ρ w = 1 → Good (cuts τ w)
  /-- Only commutators with short identities need be controlled. -/
  comm : ∀ p w : Word A, w.length ≤ 4*B → read ρ w = 1 →
    Good (fun i => bracket (cuts τ p i) (cuts τ w i))

variable {τ : N → A → H} {Good : (N → H) → Prop}

omit [Laws G] in
theorem Stable.patch (s : Stable ρ B τ Good) (p : Patch A) (h : p.Short ρ B) :
    Good (cuts τ p.word) := by
  have z := s.mul (s.comm p.pre p.body h.1 h.2) (s.short p.body h.1 h.2)
  have f : (fun i => bracket (cuts τ p.pre i) (cuts τ p.body i) * cuts τ p.body i) =
      cuts τ p.word := by
    funext i
    simp only [cuts,Patch.word,read_append,read_rev,bracket]
    rw [assoc _ (read (τ i) p.body)⁻¹,left_inv,mul_one,assoc]
  rwa [f] at z

omit [Laws G] in
theorem Stable.emit (s : Stable ρ B τ Good) (t : List (Patch A)) (h : ∀ p ∈ t, p.Short ρ B) :
    Good (cuts τ (emit t)) := by
  induction t with
  | nil => exact s.empty
  | cons p t i =>
    have f : cuts τ (LoopShortening.emit (p::t)) =
        fun i => cuts τ p.word i * cuts τ (LoopShortening.emit t) i := by
      funext i; exact read_append _ _ _
    rw [f]
    exact s.mul (s.patch p (h p List.mem_cons_self)) (i (fun r hr => h r (List.mem_cons_of_mem _ hr)))

theorem Deform.transfer (d : Deform ρ B x y n) (s : Stable ρ B τ Good)
    (hx : Good (cuts τ x)) : Good (cuts τ y) := by
  obtain ⟨t,_,h,e⟩ := d.factor
  have f : cuts τ y = fun i => cuts τ (emit t) i * cuts τ x i := funext fun i => e H (τ i)
  rw [f]
  exact s.mul (s.emit t h) hx

def single (w : Word A) (i : Nat) : Word A := w[i]?.toList

theorem single_route (w : Word A) : route (single w) 0 w.length = w := by
  have aux (n i : Nat) (len : i+n=w.length) : route (single w) i n = w.drop i := by
    induction n generalizing i with
    | zero => rw [route,List.drop_eq_nil_of_le (by omega)]
    | succ k ih =>
      have e : i < w.length := by omega
      rw [route,ih (i+1) (by omega),single,List.getElem?_eq_getElem e,List.drop_eq_getElem_cons e]
      rfl
  simpa using aux w.length 0 (Nat.zero_add _)

/-- A finite mesh for the original word. Only the exact products of the
mixed and interior increments require short factorizations. A top-row
edge is always the original letter, including its sign. -/
structure Mesh (ρ : A → G) (B m : Nat) (w : Word A) where
  V : Nat → Nat → G
  positive : 0 < m
  bottom : ∀ i, i ≤ w.length → V 0 i = 1
  top : ∀ i, i ≤ w.length → V m i = read ρ (w.take i)
  left : ∀ t, t ≤ m → V t 0 = 1
  right : ∀ t, t ≤ m → V t w.length = 1
  horizontal : ∀ t, 0 < t → t < m → ∀ i, i < w.length →
      ∃ x : Word A, x.length ≤ B ∧ V t i * read ρ x = V t (i+1)
  diagonal : ∀ t, t < m → Cross ρ B w.length (V (t+1)) (V t)

theorem Mesh.deform (P : Mesh ρ B m x) (hb : 0 < B) :
    Deform ρ B [] x (m*x.length) := by
  have top : Row ρ B x.length (P.V m) (single x) := by
    intro i hi
    rw [P.top _ (by omega),P.top _ hi,List.take_add_one,read_append]
    refine ⟨?_,rfl⟩
    rw [single,List.getElem?_eq_getElem hi]
    exact hb
  have d := contract P.positive P.bottom
    (fun t h => (P.left _ (by omega)).trans (P.left _ h).symm)
    (fun t h => (P.right _ (by omega)).trans (P.right _ h).symm)
    P.horizontal P.diagonal top
  rwa [single_route] at d

/-- Uniform in the mesh size. There is no inverse-stability or arbitrary
conjugation-stability premise for Good. Multiplicative stability and
short identities with their prefix commutators suffice. -/
theorem shorten (P : Mesh ρ B m x) (hb : 0 < B) (s : Stable ρ B τ Good) :
    Good (cuts τ x) :=
  (P.deform hb).transfer s s.empty

end SFTDimension.LoopShortening
