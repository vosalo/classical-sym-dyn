import SFTDimension.ReturnHeight
import SFTDimension.LocalDecision

/-! Positive SSE decision from a bound on the number of different
shortest vertex return times in ONE primitive chain. -/
namespace SFTDimension.ReturnWidth
open Bipartite LocalDecision
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

abbrev Node := Sigma fun n => Mat n n
def node (X : Mat d d) : Node := ⟨d,X⟩

private def decMat (R S : Mat d e) : Decidable (R=S) :=
  if h : ∀ i j, mult R i j = mult S i j then
    isTrue (Mat.ext (funext (Mat.by_rows (fun i => funext (fun j => by
      rw [← mult_cast,← mult_cast,h])))))
  else isFalse (fun eq => h (by rw [eq]; intros; rfl))

local instance : DecidableEq (Mat d e) := decMat
local instance : DecidableEq Node := by
  rintro ⟨i,X⟩ ⟨j,Y⟩
  by_cases h : i = j
  · subst j
    exact if k : X = Y then isTrue (by rw [k])
      else isFalse (fun z => k (eq_of_heq (Sigma.mk.inj z).2))
  · exact isFalse (fun z => h (Sigma.mk.inj z).1)

def mats (H d e : Nat) : List (Mat d e) :=
  (vectors (vectors (List.finRange (H+1)) e) d).map fun M =>
    Mat.fromRows (fun i j => ((M i j).val : Int)) (fun _ _ => Int.natCast_nonneg _)

theorem listed (R : Mat d e) {H : Nat} (h : ∀ i j, mult R i j ≤ H) : R ∈ mats H d e := by
  let M := fun i j => (⟨mult R i j,Nat.lt_succ_of_le (h i j)⟩ : Fin (H+1))
  refine List.mem_map.mpr ⟨M,mem_vectors (mem_vectors (List.mem_finRange)) M,?_⟩
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  rw [Mat.fromRows_unit]
  exact funext (fun j => mult_cast R i j)

def nodes (D H : Nat) : List Node :=
  (List.range (D+1)).flatMap fun n => (mats H n n).map node

def adjacent (H : Nat) (a b : Node) : Bool :=
  decide (a=b) || (mats H a.1 b.1).any fun R =>
    (mats H b.1 a.1).any fun S => decide (R.thenM S = a.2 ∧ S.thenM R = b.2)

def reach (H : Nat) : List Node → Node → Node → Bool
  | [],a,b => adjacent H a b
  | p::l,a,b => reach H l a b || (reach H l a p && reach H l p b)

theorem sound (H : Nat) (l : List Node) (a b : Node) (yes : reach H l a b = true) :
    Strong a.2 b.2 := by
  induction l generalizing a b with
  | nil =>
    simp only [reach,adjacent,Bool.or_eq_true,decide_eq_true_iff,List.any_eq_true] at yes
    rcases yes with rfl|⟨R,_,S,_,u,v⟩
    · exact .refl _
    · exact .step R S u v
  | cons p l ih =>
    rw [reach,Bool.or_eq_true,Bool.and_eq_true] at yes
    rcases yes with h|⟨u,v⟩
    · exact ih _ _ h
    · exact (ih _ _ u).trans (ih _ _ v)

theorem direct {H : Nat} {a b : Node} (l : List Node) (edge : adjacent H a b = true) :
    reach H l a b = true := by
  induction l with
  | nil => exact edge
  | cons p l ih => simp [reach,ih]

theorem join {H : Nat} {l : List Node} {a b c : Node} (hb : b ∈ l)
    (u : reach H l a b = true) (v : reach H l b c = true) : reach H l a c = true := by
  induction l generalizing a c with
  | nil => simp at hb
  | cons p l ih =>
    simp only [reach,Bool.or_eq_true,Bool.and_eq_true] at u v ⊢
    rcases List.mem_cons.mp hb with rfl|h
    · grind
    · rcases u with u|⟨u,w⟩ <;> rcases v with v|⟨v,z⟩
      · exact .inl (ih h u v)
      · exact .inr ⟨ih h u v,z⟩
      · exact .inr ⟨u,ih h w v⟩
      · exact .inr ⟨u,z⟩

inductive Route (k : Nat) : {d e : Nat} → Mat d d → Mat e e → Prop where
  | refl {d} (A : Mat d d) : Route k A A
  | step {d e} {A : Mat d d} {B : Mat e e} (R : Mat d e) (S : Mat e d) (rs : R.thenM S = A) (sr : S.thenM R = B) :
      Route k A B
  | trans {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f} (p : Route k A B) (q : Route k B C) (pb : Primitive B) (wb : Width B k) :
      Route k A C

variable {k : Nat}
theorem Route.strong (w : Route k A B) : Strong A B := by
  induction w with
  | refl => exact .refl _
  | step R S rs sr => exact .step R S rs sr
  | trans _ _ _ _ ih jh => exact ih.trans jh

def check (A : Mat d d) (B : Mat e e) (k : Nat) : Bool :=
  let D := max (max d e) (bound A k 0)
  let H := height A D
  reach H (nodes D H) (node A) (node B)

theorem check_sound (ok : check A B k = true) : Strong A B :=
  sound _ _ (node A) (node B) ok

theorem route_reach {r D : Nat} {X : Mat r r} (w : Route k A B)
    (dx : bound X k 0 ≤ D) (xa : Strong X A)
    (pa : Primitive A) (pb : Primitive B) (da : d ≤ D) (db : e ≤ D) :
    reach (height X D) (nodes D (height X D)) (node A) (node B) = true := by
  induction w with
  | refl => apply direct; simp [adjacent]
  | step R S rs sr =>
    apply direct
    have xb := xa.trans (.step R S rs sr)
    rw [adjacent,Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨R,listed _ (fun u v =>
      factor_entry R S rs sr xa pa pb u v da),List.any_eq_true.mpr
      ⟨S,listed _ (fun u v => factor_entry S R sr rs xb pb pa u v db),
        decide_eq_true ⟨rs,sr⟩⟩⟩)
  | @trans d e f A B C p q pm wm ih jh =>
    have xm := xa.trans p.strong
    have em := Nat.le_trans (rank xm pm wm) dx
    apply join _ (ih xa pa pm da em) (jh xm pm pb em db)
    exact List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨B,listed _ (fun u v => entry xm pm u v em),rfl⟩⟩

theorem check_complete (pa : Primitive A) (pb : Primitive B) (w : Route k A B) :
    check A B k = true := by
  unfold check
  exact route_reach w (by omega) (.refl _) pa pb (by omega) (by omega)

theorem check_iff (pa : Primitive A) (pb : Primitive B) (supply : Strong A B → Route k A B) :
    check A B k = true ↔ Topology.Conjugate A B := by
  rw [AllSFT.conjugate_iff]
  exact ⟨check_sound,fun h => check_complete pa pb (supply h)⟩

#print axioms check_sound
#print axioms check_complete
#print axioms check_iff
end SFTDimension.ReturnWidth
