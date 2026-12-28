import SFTDimension.RankTiling

/-! Any actual block isomorphism supplies a window on unrestricted
start predicates by local extension. Its restriction to genuine unit
tilings is exactly the original block map, without needing equal
vertex ranks. -/
namespace SFTDimension.RankTiling
open Rectangle Bipartite
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def localAct (r : Nat) (F : Point A→Point B) (X : Starts (Arrow A)) (i : Int) (y : Arrow B) : Prop :=
  ∃ x : Point A, (∀ k : Int,-(r:Int)≤k→k≤r→∀ a,X (i+k) a↔x.word k=a) ∧ (F x).word 0=y

theorem localAct_window (r : Nat) (F : Point A→Point B) : Window r (localAct r F) := by
  intro X Y i j h y
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,fun k lo hi a=>(h k lo hi a).symm.trans (hx k lo hi a),he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,fun k lo hi a=>(h k lo hi a).trans (hx k lo hi a),he⟩

theorem localAct_graph {r : Nat} {F : Point A→Point B} (h : Local r F) (x : Point A) :
    localAct r F (graph x)=graph (F x) := by
  funext i y
  apply propext
  constructor
  · rintro ⟨z,hz,he⟩
    have eq := h x z i 0 (fun k lo hi=>by
      have c := (hz k lo hi (x.word (i+k))).mp rfl
      simpa only [Int.zero_add] using c.symm)
    exact eq.trans he
  · intro hx
    refine ⟨x.shift i,fun k _ _ a=>Iff.rfl,?_⟩
    rw [h.shift]
    simpa [Point.shift,graph] using hx

noncomputable def ofBlock (F : BlockIso A B) :
    Iso (Rectangle.unit A (Nat.le_refl d)) (Rectangle.unit B (Nat.le_refl e)) where
  act := localAct F.m F.act
  inv := localAct F.n F.inv
  good := by
    intro X h
    rw [←read_spec h,localAct_graph F.forward]
    exact tiled _ _
  back := by
    intro Y h
    rw [←read_spec h,localAct_graph F.backward]
    exact tiled _ _
  left := by
    intro X h
    rw [←read_spec h,localAct_graph F.forward,localAct_graph F.backward,F.left]
  right := by
    intro X h
    rw [←read_spec h,localAct_graph F.backward,localAct_graph F.forward,F.right]
  m := F.m
  n := F.n
  forward := localAct_window _ _
  backward := localAct_window _ _

theorem ofBlock_graph (F : BlockIso A B) (x : Point A) :
    (ofBlock F).act (graph x)=graph (F.act x) := localAct_graph F.forward x

#print axioms ofBlock
end SFTDimension.RankTiling
