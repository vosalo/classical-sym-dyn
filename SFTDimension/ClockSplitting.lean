import SFTDimension.ClockAlgorithm

/-! Splitting directly from trace detection by descending principal
right ideals. This avoids computing dual bases and averaging. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring AddCommGroup OrderGraph.RationalCoordinate
open OrderGraph.Normalization (plus scale zero minus)
variable {n : Nat} (T : End n)

def coordinates : Coords (RingQ T) where
  scalar := (scalars T).re
  central := (scalars T).central
  forms := (List.finRange (n*n)).map (fun i a=>coords T a i)
  separates x h := by
    apply coords_inj T
    rw [coords_zero]
    funext i
    exact h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  cut := by
    intro f m x y a
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    have eq (b c : RingQ T) : coords T (b-c)=minus (coords T b) (coords T c) :=
      pack_sub b.val.val c.val.val
    dsimp only
    rw [eq,coords_scale]; rfl

theorem idempotent_below (v : RingQ T) (nz : v≠0) :
    ∃ r, Divides v r ∧ r*r=r ∧ r≠0 := by
  have ex : ∃ y, trace (left T (v*y))≠0 := by
    apply Classical.byContradiction
    exact fun bad=>nz (regular_nondegenerate T v
      (fun y=>Classical.byContradiction (fun h=>bad ⟨y,h⟩)))
  obtain ⟨y,hy⟩ := ex
  obtain ⟨i,z,e⟩ := (quotient_image T).regular (centralizer_regular T) (v*y)
  refine ⟨(v*y)^(i+1)*z,⟨y*((v*y)^i*z),?_⟩,by rw [←mul_assoc,e],?_⟩
  · rw [pow_succ,move_power _ (v*y) rfl]
    simp only [mul_assoc]
  · intro h
    rw [h,zero_mul] at e
    exact hy ((regular_detect T).nil _ ⟨i+1,e.symm⟩)

theorem split_ideal (W : RingQ T → Prop) (hz : W 0)
    (hs : ∀ a b, W a → W b → W (a-b)) (hm : ∀ a b, W a → W (a*b)) :
    ∃ p, W p ∧ ∀ x, W x → p*x=x := by
  apply Classical.byContradiction
  intro no
  let bad (a : RingQ T) := W (1-a)
  have step (a) (ha : bad a) : ∃ b, bad b ∧ Divides a b ∧ ¬Divides b a := by
    have ex : ∃ x, W x ∧ a*x≠0 := by
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨1-a,ha,fun x hx=>?_⟩
      have z : a*x=0 := Classical.byContradiction (fun h=>none ⟨x,hx,h⟩)
      rw [submul,one_mul,z]; grind
    obtain ⟨x,hx,nz⟩ := ex
    obtain ⟨r,dr,id,nr⟩ := idempotent_below T (a*x) nz
    have da : Divides a r := Divides.chain ⟨x,rfl⟩ dr
    refine ⟨a-r*a,?_,TraceLaws.shrink da id nr⟩
    have wx : W (a*x) := by
      have w := hs _ _ hx (hm _ x ha)
      rw [submul,one_mul] at w
      exact (show x-(x-a*x)=a*x by grind) ▸ w
    have wr : W r := by
      obtain ⟨y,rfl⟩ := dr
      exact hm _ y wx
    have w := hs _ _ ha (hs _ _ hz (hm _ a wr))
    unfold bad
    exact (show 1-a-(0-r*a)=1-(a-r*a) by grind) ▸ w
  exact descent (coordinates T) bad step 1 (by unfold bad; rw [sub_self]; exact hz)

open OrderGraph OrderGraph.CornerCoordinateEvaluation
namespace Frame
variable {T} {m : Nat} {e : RingQ T} {p : Node m (count T)}
variable (L : Frame T e p)
local notation "E" => End.encoding m

include L in
theorem retraction (W : VecQ m → Prop) (hw : Normalization.Space W)
    (inv : ∀ i x, W x → W ((E).mark p i x)) :
    ∃ F : End m, (∀ x,W (F x)) ∧ (∀ x,W x → F x=x) ∧
      F*(E).time p=(E).time p*F ∧ ∀ i,F*(E).mark p i=(E).mark p i*F := by
  have stable (a : RingQ T) (x : VecQ m) (hx : W x) : W (L.rightMap a x) := by
    obtain ⟨l,rfl⟩ := marksSpan T a
    rw [read_comb]
    induction l with
    | nil =>
      change W (End.scalar 0 x)
      rw [End.scalar_zero]; exact hw.zero
    | cons h l ih =>
      obtain ⟨a,i⟩ := h
      exact hw.add (hw.mul a (inv i x hx)) ih
  let I (a : RingQ T) := e*a=a ∧ W (L.coords a)
  have z : L.coords 0=zero := by
    have t:=L.coords_add 0 0
    rw [add_zero] at t
    funext i
    have eq := congrFun t i
    simp only [plus] at eq
    change _=0
    grind
  have iz : I 0 := ⟨mul_zero _,by rw [z]; exact hw.zero⟩
  have sub (a b) (ha : I a) (hb : I b) : I (a-b) := by
    refine ⟨by rw [mulsub,ha.1,hb.1],?_⟩
    have eq : L.coords (a-b)=minus (L.coords a) (L.coords b) := by
      have t:=L.coords_add (a-b) b
      rw [show a-b+b=a by grind] at t
      funext i
      have h := congrFun t i
      simp only [plus] at h
      simp only [minus]
      grind
    rw [eq]; exact hw.sub ha.2 hb.2
  have mul (a b) (ha : I a) : I (a*b) := by
    refine ⟨by rw [←mul_assoc,ha.1],?_⟩
    have w := stable b _ ha.2
    change W (L.coords (L.read (L.coords a)*b)) at w
    rwa [L.right ha.1] at w
  obtain ⟨a,ha,fix⟩ := split_ideal T I iz sub mul
  refine ⟨L.leftMap L a,fun x=>(mul a (L.read x) ha).2,?_,?_,?_⟩
  · intro x hx
    apply L.inj
    rw [L.leftEval L ha.1,fix _ ⟨L.support x,by rwa [L.left]⟩]
  · rw [←L.timeMap]; exact L.leftInter L ha.1 _
  · intro i; rw [←L.markMap]; exact L.leftInter L ha.1 _

end Frame
end SFTDimension.ClockTrace
