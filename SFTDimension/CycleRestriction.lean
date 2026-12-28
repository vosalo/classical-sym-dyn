import SFTDimension.CycleFinal

/-! Exact restriction of products, including at transient vertices.
The final subset is fixed by the forward matrix. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport BridgeEnds BridgeDecompose Bipartite MultiBridgeImage

private theorem push_comp {d e f : Nat} (p : Fin d → Bool) (R : Mat d e) (T : Mat e f) :
    push p (R.thenM T) = push (push p R) T := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [push,decide_eq_true_eq]
  constructor
  · rintro ⟨i,u,v⟩
    obtain ⟨k,s,t⟩ := split_pos v
    exact ⟨k,⟨i,u,s⟩,t⟩
  · rintro ⟨k,⟨i,u,s⟩,t⟩
    exact ⟨i,u,then_pos s t⟩

private theorem push_id {d : Nat} (p : Fin d → Bool) : push p (Mat.id d) = p := by
  funext j
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨i,u,v⟩ := of_decide_eq_true h
    exact carries_id p i j u v
  · intro h
    exact carries_push p _ j j h (by simp [mult,Mat.id,unitVec])

theorem restrict_exact {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}
    (h : Product A B R) (p : Fin d → Bool) (hp : Closed p A) :
    Closed (push p R) B ∧ ∀ c, Product (mask p p c A) (mask (push p R) (push p R) c B)
      (mask p (push p R) c R) := by
  induction h with
  | @nil d A =>
    rw [push_id]
    exact ⟨hp,fun c => .edge (elementary_of_factors _ (mask p p c A)
      ((carries_id p).mask_then hp c) (Carries.mask_then hp (carries_id p) c))⟩
  | @edge d e A B R S h =>
    have rs : R.thenM S = A := Mat.ext (funext h.rs)
    have sr : S.thenM R = B := Mat.ext (funext h.sr)
    have f := carries_push p R
    have g : Carries (push p R) p S := carries_back (by rwa [rs])
    refine ⟨by rw [←sr]; exact g.thenM f,fun c => ?_⟩
    exact .edge (elementary_of_factors _ (mask (push p R) p c S)
      (by rw [f.mask_then g,rs]) (by rw [g.mask_then f,sr]))
  | @append d e f A B C P Q _ _ ih jh =>
    obtain ⟨u,v⟩ := ih p hp
    obtain ⟨a,b⟩ := jh _ u
    rw [push_comp]
    refine ⟨a,fun c => ?_⟩
    rw [←(carries_push p P).mask_then (carries_push _ Q)]
    exact (v c).append (b c)

variable {d e r n k l : Nat} {P : Mat d d} {Q : Mat r r} {H : Mat e e}
  {X T : Mat d e} {Y : Mat r e} {D : Mat d r} {S : Mat (r+e) (d+e)}

theorem upstream (h : Product (upper P X H) (upper Q Y H) (upper D T (Mat.id e))) :
    Product P Q D := by
  have g : push (down d e) (upper D T (Mat.id e)) = down r e := by
    funext j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro a
      obtain ⟨i,p,b⟩ := of_decide_eq_true a
      cases i using Fin.addCases with
      | left => simp at p
      | right i =>
        cases j using Fin.addCases with
        | left => rw [bl] at b; contradiction
        | right => simp
    · intro a
      cases j using Fin.addCases with
      | left => simp at a
      | right j =>
        exact carries_push _ _ (j.natAdd d) _ (down_right _) (by rw [br]; simp [mult,Mat.id,unitVec])
  have t := (restrict_exact h _ (down_closed P X H)).2
  rw [g] at t
  exact (BridgeUnpad.unpad t).1

theorem phase_of_se (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (h : SE (upper P X H) (upper Q Y H) (upper D T (Mat.id e)) S k) :
    Phased P X H T := by
  let V := S.thenM ((upper P X H).pow (k*n-k))
  have g : (upper D T (Mat.id e)).thenM V = (upper P X H).pow (k*n) :=
    Mat.ext (funext (PowerLift.power_edge h (Nat.le_mul_of_pos_right k hn)).rs)
  rw [power_upper,repeats cy] at g
  intro i j p
  have id : upper D T (Mat.id e) (unitVec (j.natAdd d)) = unitVec (j.natAdd r) := by
    funext t
    rw [← mult_cast]
    cases t using Fin.addCases with
    | left t =>
      have ne : j.natAdd r ≠ t.castAdd e := by simp [Fin.ext_iff]; omega
      rw [bl]; simp [unitVec,ne]
    | right t => rw [br,mult_cast]; simp [unitVec,Mat.id,Fin.ext_iff]
  have z : mult V (j.natAdd r) (j.natAdd d) = 1 := by
    have q := congrArg (fun M => mult M (j.natAdd d) (j.natAdd d)) g
    simp only [br] at q
    simp only [mult,Mat.thenM,id] at q
    simpa [mult,Mat.id,unitVec] using q
  have a := ArithMixReduce.term_le (upper D T (Mat.id e)) V (i.castAdd e) (j.natAdd r) (j.natAdd d)
  rw [g,z,BridgeDecompose.tr,BridgeDecompose.tr,Nat.mul_one] at a
  exact ⟨k*n,repeats cy k,Nat.lt_of_lt_of_le p a⟩

def Delayed {a b : Nat} (A : Mat a a) (B : Mat b b) (R : Mat a b) :=
  ∃ m, Product A B ((A.pow m).thenM R)

theorem peel_iff (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (h : SE (upper P X H) (upper Q Y H) (upper D T (Mat.id e)) S k) :
    Delayed (upper P X H) (upper Q Y H) (upper D T (Mat.id e)) ↔ Delayed P Q D := by
  constructor
  · rintro ⟨m,a⟩
    have t := LoopTransfer.add_delay a (Nat.le_mul_of_pos_right m hn)
    rw [power_upper,Bridge.product,repeats cy,times_id] at t
    simp only [times_id] at t
    exact ⟨m*n,upstream t⟩
  · rintro ⟨m,a⟩
    exact attach ⟨n,hn,cy⟩ a (Mat.ext (funext h.forward)) (phase_of_se hn cy h)

theorem path_iff_delayed {A : Mat d d} {B : Mat r r} {V : Mat r d}
    (h : SE A B D V (k+l)) : Path A B h.iso.act ↔ Delayed A B D := by
  have g : Represents h.iso.act D k := map_rep _ h.forward k
  rw [path_iff_product g,Delayed]
  apply exists_congr
  intro m
  rw [show (A.pow m).thenM D = D.thenM (B.pow m) from
    Mat.ext (funext (Dim.commute_pow D h.forward m))]

theorem marked_iff (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (h : SE (upper P X H) (upper Q Y H) (upper D T (Mat.id e)) S (k+l))
    {V : Mat r d} (v : SE P Q D V (k+l)) :
    (∃ F : BlockIso (upper P X H) (upper Q Y H), PlaqueAction.canonical F = h.iso.act) ↔
      ∃ G : BlockIso P Q, PlaqueAction.canonical G = v.iso.act := by
  rw [PreparedActualExistence.realizes_iff_path h.iso,PreparedActualExistence.realizes_iff_path v.iso,
    path_iff_delayed h,path_iff_delayed v,peel_iff hn cy h]

def first (S : Mat (r+e) (d+e)) : Mat r d :=
  block S (fun i => i.castAdd e) (fun j => j.castAdd e)

theorem restrict_se (h : SE (upper P X H) (upper Q Y H) (upper D T (Mat.id e)) S k) :
    SE P Q D (first (d:=d) (e:=e) (r:=r) S) k := by
  have g : (upper D T (Mat.id e)).thenM S = (upper P X H).pow k := Mat.ext (funext h.rs)
  obtain ⟨V,Z,J,rfl⟩ := decompose (d:=r) (e:=e) (f:=d) (g:=e) S (by
    intro i j
    have t := ArithMixReduce.term_le (upper D T (Mat.id e)) S
      (i.natAdd d) (i.natAdd r) (j.castAdd e)
    rw [g,power_upper,bl,br,show mult (Mat.id e) i i = 1 by simp [mult,Mat.id,unitVec],
      Nat.one_mul] at t
    omega)
  have f : (upper P X H).thenM (upper D T (Mat.id e)) =
      (upper D T (Mat.id e)).thenM (upper Q Y H) := Mat.ext (funext h.forward)
  have b : (upper Q Y H).thenM (upper V Z J) =
      (upper V Z J).thenM (upper P X H) := Mat.ext (funext h.backward)
  have t : (upper V Z J).thenM (upper D T (Mat.id e)) = (upper Q Y H).pow k :=
    Mat.ext (funext h.sr)
  simp only [Bridge.product,power_upper] at f b g t
  rw [show first (d:=d) (r:=r) (e:=e) (upper V Z J) = V from
    AllSFT.by_mult fun i j => by rw [first,block_mult,tl]]
  exact ⟨fun x => congrArg (fun M => M x) (upper_injective f).1,
    fun x => congrArg (fun M => M x) (upper_injective b).1,
    fun x => congrArg (fun M => M x) (upper_injective g).1,
    fun x => congrArg (fun M => M x) (upper_injective t).1⟩

/-- Decide realization for a supplied aligned shift equivalence between
primitive sources with finite-order sinks. -/
theorem screen_iff (p : Primitive P) (q : Primitive Q)
    (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (h : SE (upper P X H) (upper Q Y H) (upper D T (Mat.id e)) S (k+l)) :
    Signed.Effective.screen P Q D (first (d:=d) (r:=r) (e:=e) S) k l = some true ↔
      ∃ F : BlockIso (upper P X H) (upper Q Y H), PlaqueAction.canonical F = h.iso.act := by
  rw [ExactRange.screen_realization p q,marked_iff hn cy h (restrict_se h)]
  exact ⟨fun ⟨_,hit⟩ => hit,fun hit => ⟨restrict_se h,hit⟩⟩

#print axioms restrict_exact
#print axioms marked_iff
#print axioms screen_iff
end SFTDimension.CycleFire
