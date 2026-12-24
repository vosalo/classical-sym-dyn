import SFTDimension.TransportOrientation

/-!
Directed graph saturation after sign normalization. Primitive endpoints
suffice, even if the intermediate clocks are signed and of varying sizes.
-/

namespace SFTDimension.Signed
open Effective FiniteImage OrbitCount
variable {d e f : Nat} {X : Mat d d} {Y : Mat e e} {Z : Mat f f} {Q G : Type}

namespace Transport
open Cone
local infixl:70 " ⬝ " => ZMat.mul

variable {u v : Transport (integral X) (integral Y)}

theorem positive_comp {w : Transport (integral Y) (integral Z)}
    (x : Primitive X) (z : Primitive Z) (p : u.Positive) (q : w.Positive) :
    (u.comp w).Positive :=
  (u.comp w).positive_of_ahead x z (ahead_comp (pos_ahead p) (pos_ahead q))

theorem ahead_aligned (h : u.Aligned v) (p : u.Ahead) : v.Ahead := by
  obtain ⟨a,b,_,g⟩ := h
  obtain ⟨n,t⟩ := p
  have eq : v.R ⬝ (integral Y).iter (b+n) = u.R ⬝ (integral Y).iter (a+n) := by
    apply zeq
    intro w
    change (integral Y).iter (b+n) (v.R w) = (integral Y).iter (a+n) (u.R w)
    rw [iter_add,iter_add,g]
  refine ⟨b+n,?_⟩
  rw [eq]
  exact u.ahead_later t (by omega)

theorem aligned_opposite (h : u.Aligned v) : u.opposite.Aligned v.opposite := by
  obtain ⟨a,b,t,g⟩ := h
  refine ⟨a,b,t,fun w => ?_⟩
  change (integral Y).iter a (fun i => -u.R w i) = (integral Y).iter b (fun i => -v.R w i)
  funext i
  rw [ZMat.neg,ZMat.neg,g]

theorem normalized_aligned (x : Primitive X) (y : Primitive Y) (h : u.Aligned v) {i : Nat}
    (hi : 0 < i) : (u.normalize x y).val.val i = (v.normalize x y).val.val i := by
  have p := (u.normalize x y).property.1
  have q := (v.normalize x y).property.1
  rcases (u.normalize x y).property.2 with a|a <;>
      rcases (v.normalize x y).property.2 with b|b <;> rw [a,b] <;> rw [a] at p <;> rw [b] at q
  · exact h.val_eq hi
  · exact (v.opposite_false x (v.positive_of_ahead x y (ahead_aligned h (pos_ahead p))) q).elim
  · exact (v.opposite_false x q (v.opposite.positive_of_ahead x y
      (ahead_aligned (aligned_opposite h) (pos_ahead p)))).elim
  · exact (aligned_opposite h).val_eq hi

theorem normalized_comp {w : Transport (integral Y) (integral Z)}
    (x : Primitive X) (y : Primitive Y) (z : Primitive Z) {i : Nat} (hi : 0 < i) :
    ((u.comp w).normalize x z).val.val i =
      ((u.normalize x y).val.val i + (w.normalize y z).val.val i) % i := by
  let v := (u.normalize x y).val.comp (w.normalize y z).val
  have pv : v.Positive :=
    positive_comp x z (u.normalize x y).property.1 (w.normalize y z).property.1
  rw [← comp_val _ _ hi]
  change ((u.comp w).normalize x z).val.val i = v.val i
  have uv : v = u.comp w ∨ v = (u.comp w).opposite := by
    unfold v
    rcases (u.normalize x y).property.2 with a|a <;>
      rcases (w.normalize y z).property.2 with b|b <;> rw [a,b]
    · exact Or.inl rfl
    · right; simp only [comp,opposite,mul_opp,opp_mul]
    · right; simp only [comp,opposite,mul_opp,opp_mul]
    · left; simp only [comp,opposite,mul_opp,opp_mul,opp_opp]
  have pg := ((u.comp w).normalize x z).property.1
  rcases ((u.comp w).normalize x z).property.2 with a|a <;> rw [a] at pg ⊢ <;>
      rcases uv with b|b <;> rw [b] at pv ⊢
  · exact ((u.comp w).opposite_false x pg pv).elim
  · exact ((u.comp w).opposite_false x pv pg).elim

theorem detour {A : ZMat d d} {B : ZMat e e} {C : ZMat f f} {l : Nat}
    {L : ZMat l l} (t : Transport A B) (v : Transport C B) (w : Transport B L) :
    ((t.comp v.flip).comp (v.comp w)).Aligned (t.comp w) := by
  refine ⟨0,v.k+v.l,?_,?_⟩
  · simp only [comp,flip]; omega
  · intro x
    change w.R (v.R (v.S (t.R x))) = L.iter (v.k+v.l) (w.R (t.R x))
    rw [v.se.sr,w.se.power]

end Transport


namespace Network
variable [DecidableEq Q] (M : Network X Y Q G)
variable (x : Primitive X) (y : Primitive Y)

theorem start_chosen : M.chosen M.sys.start M.reaches_start = M.inlet := by
  have aux (w : List G) (eq : M.sys.eval w = M.sys.start) (h : w = []) :
      M.ending w M.sys.start eq = M.inlet := by subst w; rfl
  unfold chosen
  apply aux
  exact M.sys.rep_start _

def gens (p : Primitive X) : List (Data X X) :=
  M.loops.map (fun v => v.ordinary p p)

def origin (p : Primitive X) (q : Primitive Y) (h : M.sys.Reach M.goal) : Data X Y :=
  (M.base h).ordinary p q

theorem gens_length : (M.gens x).length ≤ M.vertices.length * M.sys.letters.length := by
  rw [gens,List.length_map]
  exact M.loops_length

/-- Keeping a continuation in the induction allows orientation of all
transports at the original primitive inputs. There is no order assumption
on the intermediate signed clocks. -/
theorem compose_normal (w : List G) (hw : w ⊆ M.sys.letters) :
    ∃ vs, vs ⊆ M.gens x ∧ vs.length = w.length ∧
      ∀ t : Transport (M.clock (M.sys.eval w)) (integral Y), ∀ i, 0 < i →
        chi (expand (((M.chosen _ ⟨w,hw,rfl⟩).comp t).ordinary x y) vs).iso i =
        ((M.route w).comp t |>.normalize x y).val.val i := by
  induction w with
  | nil =>
    refine ⟨[],by simp,rfl,fun t i hi => ?_⟩
    change chi (((M.chosen M.sys.start _).comp t).ordinary x y).iso i =
      ((M.inlet.comp t).normalize x y).val.val i
    rw [M.start_chosen]
    exact Transport.positiveData_val _ _ hi
  | cons a w ih =>
    obtain ⟨ha,h⟩ := List.cons_subset.mp hw
    obtain ⟨vs,hs,l,g⟩ := ih h
    let q := M.sys.eval w
    have hq : M.sys.Reach q := ⟨w,h,rfl⟩
    let edge := M.edge q a
    let v := M.chosen (M.sys.step q a) (M.sys.reach_step hq ha)
    let r := M.loopAt q hq a ha
    let u := r.ordinary x x
    have hu : u ∈ M.gens x := List.mem_map.mpr ⟨r,M.loop_mem _ _ _ _,rfl⟩
    refine ⟨vs ++ [u],List.append_subset.mpr ⟨hs,by simpa⟩,
      by simp [l],fun t i hi => ?_⟩
    have gg := g (edge.comp t) i hi
    have join : ∀ (cs : List (Data X X)) (a b : Data X Y),
        chi a.iso i = chi b.iso i → chi (expand a cs).iso i = chi (expand b cs).iso i := by
      intro cs
      induction cs with
      | nil => exact fun _ _ g => g
      | cons c cs ih =>
        intro a b z
        rw [expand,expand,before_val _ _ hi,before_val _ _ hi,ih _ _ z]
    have app (cs : List (Data X X)) (b : Data X Y) :
        expand b (cs ++ [u]) = expand (before u b) cs := by
      induction cs with
      | nil => rfl
      | cons c cs ih => rw [List.cons_append,expand,expand,ih]
    rw [app]
    refine Eq.trans (join vs _ _ ?_) (gg.trans ?_)
    · let c := (v.comp t).ordinary x y
      change chi (before u c).iso i = _
      rw [before_val _ _ hi]
      have hv : chi c.iso i = ((v.comp t).normalize x y).val.val i :=
        Transport.positiveData_val _ _ hi
      have hu' : chi u.iso i = (r.normalize x x).val.val i :=
        Transport.positiveData_val _ _ hi
      rw [hv,hu',← Transport.normalized_comp _ _ _ hi]
      apply Eq.trans (Transport.normalized_aligned x y
        (Transport.detour ((M.chosen q hq).comp edge) v t) hi)
      have endEq : chi (((M.chosen q hq).comp (edge.comp t)).ordinary x y).iso i =
          (((M.chosen q hq).comp (edge.comp t)).normalize x y).val.val i :=
        Transport.positiveData_val _ _ hi
      rw [endEq]
      refine Transport.normalized_aligned x y ?_ hi
      exact ⟨0,0,by simp [Transport.comp,Nat.add_assoc],fun _ => rfl⟩
    · rw [route]
      refine Transport.normalized_aligned x y ?_ hi
      exact ⟨0,0,by simp [Transport.comp,Nat.add_assoc,edge,q],fun _ => rfl⟩


theorem span_paths (w : List G) (hw : w ⊆ M.sys.letters) (eq : M.sys.eval w = M.goal) :
    ∃ vs, vs ⊆ M.gens x ∧ vs.length = w.length ∧
      ∀ i, 0 < i →
        chi (expand (M.origin x y ⟨w,hw,eq⟩) vs).iso i =
        ((M.finish w eq).normalize x y).val.val i := by
  have aux (q : Q) (eq : M.sys.eval w = q) (out : Transport (M.clock q) (integral Y)) :
      ∃ vs, vs ⊆ M.gens x ∧ vs.length = w.length ∧
      ∀ i, 0 < i →
        chi (expand (((M.chosen q ⟨w,hw,eq⟩).comp out).ordinary x y) vs).iso i =
        (((M.ending w q eq).comp out).normalize x y).val.val i := by
    subst q
    obtain ⟨vs,h,e,g⟩ := M.compose_normal x y w hw
    exact ⟨vs,h,e,g out⟩
  exact aux M.goal eq M.outlet

/-- This covers only the numerical characters at absent periods.
Walk endpoints are normalized, so no orientation promise remains. -/
def SignCoverage (x : Primitive X) (y : Primitive Y) : Prop :=
  ∀ U : Iso X Y, ∃ w, w ⊆ M.sys.letters ∧ ∃ eq : M.sys.eval w = M.goal,
    ∀ i, Data.Gap X i → ((M.finish w eq).normalize x y).val.val i = chi U i

def orientedCandidates (x : Primitive X) (y : Primitive Y) : List Coset :=
  if h : M.goal ∈ M.visited then
    [(M.origin x y ((M.visited_iff _).mp h)).coset (M.gens x)]
  else []

def solve (x : Primitive X) (y : Primitive Y) : Bool :=
  Unmarked.test X Y (M.orientedCandidates x y)

omit [DecidableEq Q] in
theorem signCoverage_of_approx
    (approx : ∀ t : Data X Y, ∃ w, w ⊆ M.sys.letters ∧
      ∃ (eq : M.sys.eval w = M.goal) (v : Transport (integral X) (integral X)),
        ((M.finish w eq).Aligned (v.comp (Transport.ofData t)) ∨
          (M.finish w eq).opposite.Aligned (v.comp (Transport.ofData t))) ∧
        ∀ i, Data.Gap X i → (v.normalize x x).val.val i = 0) : M.SignCoverage x y := by
  intro U
  obtain ⟨t,ht⟩ := Data.covers U
  obtain ⟨w,hw,eq,v,al,z⟩ := approx t
  refine ⟨w,hw,eq,fun i g => ?_⟩
  have hi : 0 < i := by have := g.1; omega
  have same : ((M.finish w eq).normalize x y).val.val i =
      ((v.comp (Transport.ofData t)).normalize x y).val.val i := by
    rcases al with a|a
    · exact Transport.normalized_aligned _ _ a hi
    · let u := M.finish w eq
      have h : (u.normalize x y).val = (u.opposite.normalize x y).val := by
        have p := (u.normalize x y).property.1
        have q := (u.opposite.normalize x y).property.1
        rcases (u.normalize x y).property.2 with s|s <;> rw [s] at p ⊢ <;>
          rcases (u.opposite.normalize x y).property.2 with r|r <;> rw [r] at q ⊢
        · exact (u.opposite_false x p q).elim
        · rw [Transport.opposite_twice]
        · rw [Transport.opposite_twice] at q
          exact (u.opposite_false x q p).elim
      change (u.normalize x y).val.val i = _
      rw [h]
      exact Transport.normalized_aligned _ _ a hi
  have p : (Transport.ofData t).Positive := by
    refine ⟨0,0,?_,?_⟩
    · intro r s
      change 0 ≤ (integral t.P).entry r s
      simp
    · intro r s
      change 0 ≤ (integral t.Q).entry r s
      simp
  have h : ((Transport.ofData t).normalize x y).val.val i =
      chi ((Transport.ofData t).ordinary x y).iso i :=
    (Transport.positiveData_val _ _ hi).symm
  rw [same,Transport.normalized_comp x x y hi,z i g,Nat.zero_add,
    Nat.mod_eq_of_lt (Transport.bound _ hi),h,Transport.ordinary_exact _ x y p hi,
    Transport.ofData_val t hi,chi_ext _ U ht hi]

private theorem codes (t : Data X Y) (gs vs : List (Data X X)) (hs : vs ⊆ gs) :
    ∃ w, w ⊆ (t.coset gs).alphabet ∧ w.length = vs.length ∧
      ∀ i, 2 ≤ i → i < (counts X).length →
        (t.coset gs).total i w % i = chi (expand t vs).iso i := by
  induction vs with
  | nil =>
    refine ⟨[],by simp,rfl,fun i hi lo => ?_⟩
    change Decision.Table.digit t.row i % i = _
    rw [t.read hi lo,Nat.mod_eq_of_lt (chi_bound _ (by omega))]
    rfl
  | cons u us ih =>
    obtain ⟨hu,p⟩ := List.cons_subset.mp hs
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
    obtain ⟨w,hw,l,val⟩ := ih p
    let a : Coset.Letter := (j,false)
    have mem : a ∈ (t.coset gs).alphabet :=
      ((t.coset gs).mem_alphabet a).mpr (by simpa [Data.coset,a])
    have vec : (t.coset gs).vector a = gs[j].row := by simp [Coset.vector,Data.coset,a,hj]
    refine ⟨a::w,List.cons_subset.mpr ⟨mem,hw⟩,by simp [l],fun i hi lo => ?_⟩
    rw [Coset.total,vec,Data.read _ hi lo,expand,before_val _ _ (by omega),← val i hi lo]
    change ((t.coset gs).total i w + chi gs[j].iso i) % i = _
    rw [Nat.add_mod_mod,Nat.add_comm]

theorem normalized_arithmetic (cov : M.SignCoverage x y) :
    Unmarked.Arithmetic (chi (A:=X) (B:=Y)) (M.orientedCandidates x y) := by
  constructor
  · intro C h w hw
    unfold orientedCandidates at h
    split at h
    next p =>
      obtain rfl := List.mem_singleton.mp h
      exact Data.real _ _ w hw
    next => contradiction
  · intro U
    obtain ⟨w,hw,eq,p⟩ := cov U
    have h : M.sys.Reach M.goal := ⟨w,hw,eq⟩
    obtain ⟨vs,hs,_,g⟩ := M.span_paths x y w hw eq
    obtain ⟨a,ha,_,v⟩ := codes (M.origin x y h) (M.gens x) vs hs
    refine ⟨_,?_,a,ha,fun i hi lo z => ?_⟩
    · rw [orientedCandidates,dif_pos ((M.visited_iff _).mpr h)]
      exact List.mem_singleton_self _
    · exact (v i hi lo).trans ((g i (by omega)).trans (p i ⟨hi,lo,z⟩))

theorem normalized_correct (cov : M.SignCoverage x y)
    (pos : ∀ t : Representative X Y, Feasible (count X) t.path.value →
      Topology.Conjugate X Y) :
    M.solve x y = true ↔ Topology.Conjugate X Y :=
  decide_with x y (image_iff_arithmetic.mpr (M.normalized_arithmetic x y cov)) pos

theorem normalized_reject (cov : M.SignCoverage x y)
    (no : M.solve x y = false) : ¬ Topology.Conjugate X Y :=
  rejected_character x y (M.normalized_arithmetic x y cov) no

end Network
end SFTDimension.Signed

