import SFTDimension.WatchParse
import SFTDimension.WatchPermutation

/-! A sequence of cuts need only be found on one pruned input. Transport
the closed downstream sets by ordinary SE and relabel the other input
recursively. No splitting or conjugacy of the target is assumed. -/
namespace SFTDimension.Shear.Watch
open Bridge Signed Signed.Effective BridgeGrowth Components
open MultiBridgeImage BridgeTransport BridgeEnds Bipartite VertexRelabel LoopTransfer
variable {d e r f l : Nat} {A : Mat d d} {B : Mat e e} {C : Mat l l}
   {P : Mat d d} {X : Mat d e} {H : Mat e e}
   {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {z : Bool}

theorem Shape.left (s : Shape z A B) : Shape z A A := by
  induction s with
  | stop c l x _ => exact .stop c l x x
  | step p _ x _ _ ih => exact .step p p x x ih

private theorem fan_all (x : Rooted P X H) (i : Fin (d+e)) : fan X H i = true := by
  cases i using Fin.addCases with
  | left i => exact fan_l i
  | right j =>
    rw [fan_r]
    obtain ⟨n,k,h⟩ := x j
    obtain ⟨v,u,w⟩ := split_pos h
    apply decide_eq_true
    refine ⟨k,v,u,?_⟩
    cases n with
    | zero =>
      left
      by_cases eq : v = j
      · exact eq
      · simp [Mat.pow,Mat.id,mult,unitVec,eq] at w
    | succ n => exact .inr (positive_power_reach (Nat.succ_pos n) w)

private theorem fed_target {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)} {m : Nat}
    (p : Primitive P) (x : Rooted P X H)
    (g : ∀ i, Reach (upper Q Y G) i i)
    (a : SE (upper P X H) (upper Q Y G) R S m)
    (bw : Carries (BridgeEnds.down r f) (BridgeEnds.down d e) S) : Rooted Q Y G := by
  intro j
  obtain ⟨i,h⟩ := recurrent_column g m (j.natAdd r)
  rw [←show S.thenM R = (upper Q Y G).pow m from Mat.ext (funext a.sr)] at h
  obtain ⟨k,_,v⟩ := split_pos h
  have t := fan_carries p a bw k _ (fan_all x k) v
  rw [fan_r] at t
  exact cone_hit j t

theorem split_root (p : Primitive P) (x : Rooted P X H)
    (y : ∀ i, Reach C i i) (h : Ordinary (upper P X H) C) :
    ∃ (i j : Nat) (b : Names (i+j) l) (D : Mat i i) (T : Mat i j) (F : Mat j j),
      back b C = upper D T F ∧ Primitive D ∧ Rooted D T F ∧
      (∀ a, Reach F a a) ∧ Ordinary H F := by
  obtain ⟨R,S,m,a⟩ := h
  have cl := down_closed P X H
  obtain ⟨i,j,b,D,T,F,g,t⟩ := split_closed (closed_push cl a.forward)
  obtain ⟨left,right⟩ := rename_carries b t
  have s := compose_se a (rename_zero b C).flip
  have fw : Carries (BridgeEnds.down d e) (BridgeEnds.down i j) (R.thenM (duplication (flipped b))) :=
    (carries_push _ _).thenM right
  have bw : Carries (BridgeEnds.down i j) (BridgeEnds.down d e) ((duplication b).thenM S) :=
    left.thenM (carries_se cl a)
  rw [g] at s
  obtain ⟨_,_,_,_,_,_,_,_,u,v⟩ := aligned_parts s fw bw
  have r (k) : Reach (upper D T F) k k := by
    obtain ⟨n,hn,w⟩ := (y (b.sigma k)).pow
    apply positive_power_reach hn
    rw [←g,pow_back,read_back]; exact w
  refine ⟨_,_,b,D,T,F,g,primitive_of_recurrent_se p ?_ u,
    fed_target p x r s bw,?_,_,_,_,v⟩
  · intro k
    obtain ⟨n,hn,w⟩ := (r (k.castAdd j)).pow
    rw [power_upper,upper_ll] at w
    exact positive_power_reach hn w
  · intro k
    obtain ⟨n,hn,w⟩ := (r (k.natAdd i)).pow
    rw [power_upper,upper_rr] at w
    exact positive_power_reach hn w

theorem paired_from (s : Shape z A C) (y : ∀ i, Reach B i i) (h : Ordinary A B) :
    ∃ q : Names e e, Shape z A (back q B) := by
  induction s generalizing e with
  | @stop a b n M N c l u _ =>
    let q : Names e e := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have eq : back q B = B := rfl
    refine ⟨q,?_⟩
    rw [eq]
    exact .stop c l u (se_power_wait c.pos h u y)
  | @step a b i j z P X H Q Y G p _ x _ _ ih =>
    obtain ⟨m,n,q,D,T,F,g,t,f,r,v⟩ := split_root p x y h
    obtain ⟨u,s⟩ := ih r v
    obtain ⟨w,W,e1,e2⟩ := adjust q g u f
    have size := names_eq w
    subst e
    refine ⟨w,?_⟩
    rw [e1]
    exact .step p t x e2 s

theorem paired (s : Shape z A A) (y : ∀ i, Reach B i i) (h : Ordinary A B) :
    ∃ q : Names e e, Shape z A (back q B) := paired_from s y h

#print axioms split_root
#print axioms paired
end SFTDimension.Shear.Watch
