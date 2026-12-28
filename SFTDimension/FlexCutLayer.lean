import SFTDimension.FlexCutSum

/-! A cut integral can be analyzed on a quotient without constructing
the ordered list of cuts. Coincident cuts contribute zero on the
branches on which membership would be ambiguous. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {a₁ : VecQ m → Rat} {H : Lat m → End m} {W : Lat m} {x : VecQ m}
  {l : List (VecQ m)} {c lo hi : Rat}

def cutLength (lo hi c : Rat) := min hi (max lo c)-lo

theorem cut_add {t : Rat} (a : lo≤t) (b : t≤hi) :
    cutLength lo hi c = cutLength lo t c+cutLength t hi c := by
  unfold cutLength; grind

private theorem len_low (h : lo≤hi) (a : ¬lo<c) : cutLength lo hi c=0 := by unfold cutLength; grind
private theorem len_high (h : lo≤hi) (a : ¬c<hi) : cutLength lo hi c=hi-lo := by unfold cutLength; grind
private theorem midpos {r : Rat} (h : lo<min hi (max lo r)) (z : c<min hi (max lo r)) : c<r := by grind
private theorem midneg {r : Rat} (h : min hi (max lo r)<hi) (z : min hi (max lo r)<c) : ¬c≤r := by grind
theorem cut_leaf (hw : Normalization.Space W) (x y : VecQ m) (e : lo≤hi)
    (left : lo<c → y=x) (right : c<hi → W y) :
    W (minus (scale (hi-lo) y) (scale (cutLength lo hi c) x)) := by
  by_cases a : lo<c
  · rw [left a]
    by_cases b : c<hi
    · have h : W x := left a ▸ right b
      exact hw.sub (hw.mul _ h) (hw.mul _ h)
    · rw [len_high e b]
      have z (x : VecQ m) : minus x x=zero := by funext i; simp only [minus,zero]; grind
      rw [z]; exact hw.zero
  · have z (x : VecQ m) : scale 0 x=zero := by funext i; simp only [scale,zero]; grind
    rw [len_low e a,z]
    by_cases b : c<hi
    · exact hw.sub (hw.mul _ (right b)) hw.zero
    · rw [show hi-lo=0 by grind,z]; exact hw.sub hw.zero hw.zero

theorem cut_layer_aux (hw : Normalization.Space W) (l : List (VecQ m))
    (P : Lat m) (e : lo≤hi)
    (left : lo<hi → lo<c → ∀ Q : Lat m, (∀ y,P y→Q y) → (∀ y∈l, c≤a₁ y→Q y) → H Q x=x)
    (right : lo<hi → c<hi → ∀ Q : Lat m, (∀ y,Q y→P y ∨ y∈l ∧ c<a₁ y) → W (H Q x)) :
    W (minus (cutSum a₁ H P lo hi l x) (scale (cutLength lo hi c) x)) := by
  induction l generalizing P lo hi with
  | nil =>
    by_cases h : ¬lo<hi
    · have eq : hi=lo := by grind
      subst hi
      have zz : cutLength lo lo c=0 := by unfold cutLength; grind
      rw [cutSum,zz]
      have ee : minus ((End.scalar (lo-lo)*H P : End m) x) (scale 0 x)=zero := by
        funext i; change (lo-lo)*(H P x i)-0*x i=0; grind
      rw [ee]; exact hw.zero
    have h := Classical.byContradiction h
    apply cut_leaf hw x (H P x) e
    · intro u; exact left h u P (fun _ z=>z) (by simp)
    · intro u; exact right h u P (fun _ z=>.inl z)
  | cons y l ih =>
    let t := min hi (max lo (a₁ y))
    have tl : lo≤t := by unfold t; grind
    have th : t≤hi := by unfold t; grind
    have u := ih (fun z=>P z ∨ z=y) tl (by
      intro lt z Q inc mem; apply left (by grind) z Q (fun x hx=>inc _ (.inl hx))
      intro a ha b; rcases List.mem_cons.mp ha with rfl|g
      · exact inc _ (.inr rfl)
      · exact mem a g b) (by
      intro lt z Q inc; apply right (by grind) (by grind) Q
      intro a h; rcases inc a h with (g|rfl)|⟨g,b⟩
      · exact .inl g
      · exact .inr ⟨List.mem_cons_self,midpos lt z⟩
      · exact .inr ⟨List.mem_cons_of_mem _ g,b⟩)
    have v := ih P th (by
      intro lt z Q inc mem; apply left (by grind) (by grind) Q inc
      intro a ha b; rcases List.mem_cons.mp ha with rfl|g
      · exact (midneg lt z b).elim
      · exact mem a g b) (by
      intro lt z Q inc; apply right (by grind) z Q
      intro a h; rcases inc a h with g|⟨g,b⟩
      · exact .inl g
      · exact .inr ⟨List.mem_cons_of_mem _ g,b⟩)
    have add (a b : VecQ m) (r s : Rat) :
        minus (plus a b) (scale (r+s) x)=plus (minus a (scale r x)) (minus b (scale s x)) := by
      funext i; simp only [minus,plus,scale]; grind
    rw [cutSum,cut_add tl th]
    change W (minus (plus _ _) _)
    rw [add]; exact hw.add u v

def cutOperator (a : VecQ m → Rat) (H : Lat m → End m) (b : Rat) (l : List (VecQ m)) :=
  cutSum a H (fun _=>False) 0 b l

theorem cut_layer (hw : Normalization.Space W) (p : 0≤c) (e : c≤hi)
    (left : ∀ Q : Lat m, (∀ y∈l, c≤a₁ y→Q y) → H Q x=x)
    (right : ∀ Q : Lat m, (∀ y,Q y→y∈l ∧ c<a₁ y) → W (H Q x)) :
    W (minus (cutOperator a₁ H hi l x) (scale c x)) := by
  have z := cut_layer_aux (a₁:=a₁) (H:=H) (c:=c) (x:=x) hw l (fun _=>False)
    (Rat.le_trans p e) (fun _ _ Q _=>left Q)
    (fun _ _ Q h=>right Q (fun y hy=>(h y hy).resolve_left id))
  rw [show cutLength 0 hi c=c by unfold cutLength; grind] at z
  exact z

theorem cut_commute (M : End m) (h : ∀ P, H P*M=M*H P) (P : Lat m) (lo hi : Rat)
    (l : List (VecQ m)) :
    cutSum a₁ H P lo hi l*M=M*cutSum a₁ H P lo hi l := by
  induction l generalizing P lo hi with
  | nil =>
    have e (k : Rat) : End.scalar k*M=M*End.scalar k := by
      apply End.ext; funext x; exact (M.lin.mul k x).symm
    rw [cutSum,mul_assoc,h,←mul_assoc,e,mul_assoc]
  | cons y l ih => rw [cutSum,right_distrib,left_distrib,ih,ih]
end SFTDimension.ClockTrace.Flex.Frame
