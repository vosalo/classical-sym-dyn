import SFTDimension.DefectDecision

/-! Extension of an arbitrary table of periodic images. Testing one
output p-word for each p-fixed point also checks the consistency of
repeated names and phases. No periodic bijection is assumed. -/
namespace SFTDimension.Defect
open OrbitCount LocalDecision WanderExtra Bipartite Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

abbrev Names (A : Mat d d) (B : Mat e e) :=
  Fin (fixed A (period d e)).length → Fin (period d e) → Arrow B

def Extends (F : BlockIso A B) (t : Names A B) : Prop :=
  ∀ i j, (F.act ((fixed A (period d e)).get i)).word (j.val:Int) = t i j

def matchesTable (f : Rule A B (bound d e)) (t : Names A B) : Bool :=
  decide (∀ i : Fin (fixed A (period d e)).length, ∀ j : Fin (period d e),
    applyRule f (word ((fixed A (period d e)).get i)) (j.val:Int) = some (t i j))

def extendTest (A : Mat d d) (B : Mat e e) (t : Names A B) :=
  (rules A B (bound d e)).any fun f => matchesTable f t &&
    (rules B A (bound d e)).any fun g => LocalDecision.check f g

theorem extendTest_iff (h : FiniteOrbits A ∨ FiniteOrbits B) (t : Names A B) :
    extendTest A B t = true ↔ ∃ F : BlockIso A B, Extends F t := by
  simp only [extendTest,List.any_eq_true,mem_rules,true_and,Bool.and_eq_true,
    LocalDecision.check_iff,matchesTable,decide_eq_true_iff]
  constructor
  · rintro ⟨f,hit,g,u,v⟩
    refine ⟨u.iso v,?_⟩
    intro i j
    apply Option.some.inj
    change word (u.act _) _ = _
    rw [u.enc]
    exact hit i j
  · rintro ⟨F,u⟩
    have eq := transfer (Topology.block_iff.mp ⟨F⟩)
    have a := h.elim id eq.mpr
    have b := eq.mp a
    let G := normalized (narrow_left a e) (narrow_right b d) (LocalCost.fact_pos _) F
    obtain ⟨f,hf⟩ := realize G.forward
    obtain ⟨g,hg⟩ := realize G.backward
    refine ⟨f,?_,g,good_of_inverse hf hg G.left,good_of_inverse hg hf G.right⟩
    intro i j
    rw [hf]
    have fix := (mem_fixed.mp (List.get_mem (fixed A (period d e)) i)).2
    have c := preserve (narrow_left a e) (narrow_right b d) (LocalCost.fact_pos _) F _ fix
    change some ((G.act _).word _) = _
    unfold G
    rw [c,u i j]

def table (H : Point A → Point B) : Names A B :=
  fun i j => (H ((fixed A (period d e)).get i)).word j.val

theorem extension (h : FiniteOrbits A ∨ FiniteOrbits B) (H : Point A → Point B)
    (maps : ∀ x : Point A, x.shift (period d e) = x →
        (H x).shift (period d e) = H x) :
    extendTest A B (table H) = true ↔
      ∃ F : BlockIso A B, ∀ x : Point A, PeriodicPoint x → F.act x = H x := by
  rw [extendTest_iff h]
  apply exists_congr
  intro F
  have eq := transfer (Topology.block_iff.mp ⟨F⟩)
  have a := h.elim id eq.mpr
  constructor
  · intro u x hx
    have fx := periodic (narrow_left a e) x hx
    have hp : 0 < period d e := LocalCost.fact_pos _
    apply window_eq hp ((F.period _ _).mpr fx) (maps x fx)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_fixed.mpr ⟨hp,fx⟩)
    exact u i
  · intro u i j
    have f := mem_fixed.mp (List.get_mem (fixed A (period d e)) i)
    unfold table
    rw [u _ ⟨_,f⟩]

#print axioms extendTest_iff
#print axioms extension
end SFTDimension.Defect
