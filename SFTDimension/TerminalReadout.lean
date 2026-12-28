import SFTDimension.LoopGenerators
import SFTDimension.CosetLag
import SFTDimension.UnipotentCharacter

/-! Arithmetic readout only at one terminal fibre. The relation tested here
may forget the central sign. No section or positive representative of an
individual loop is an input to the program. -/
namespace SFTDimension.TerminalReadout
open Signed Signed.Effective ArithMixMod ArithMixReduce ArithMixDescent
open FilteredRadical FiniteImage OrbitCount JointSigned

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def stage (A : Mat d d) (B : Mat e e) (n : Nat) : List (Data A B) :=
  (candidates (n+1) d e).flatMap fun P =>
    (candidates (n+1) e d).flatMap fun Q =>
      (List.range (n+1)).flatMap fun k =>
        (List.range (n+1)).filterMap fun l =>
          if p : SE A B P Q (k+l) then some ⟨P,Q,k,l,p⟩ else none

theorem appears (s : Data A B) : ∃ n, s ∈ stage A B n := by
  let n := cap s.P + cap s.Q + s.k + s.l
  have p : cap s.P ≤ n := by unfold n; omega
  have q : cap s.Q ≤ n := by unfold n; omega
  refine ⟨n,List.mem_flatMap.mpr ⟨s.P,mem_box (fun i j => Nat.le_trans (le_cap _ i j) p),
    List.mem_flatMap.mpr ⟨s.Q,mem_box (fun i j => Nat.le_trans (le_cap _ i j) q),
    List.mem_flatMap.mpr ⟨s.k,List.mem_range.mpr (by unfold n; omega),
    List.mem_filterMap.mpr ⟨s.l,List.mem_range.mpr (by unfold n; omega),?_⟩⟩⟩⟩⟩
  rw [dif_pos s.h]

def obtainData (test : Data A B → Bool) (yes : ∃ s, test s = true) :
    {s // test s = true} := by
  let ok (n : Nat) := (stage A B n).any test
  have ex : ∃ n, ok n = true := by
    obtain ⟨s,p⟩ := yes
    obtain ⟨n,m⟩ := appears s
    exact ⟨n,List.any_eq_true.mpr ⟨s,m,p⟩⟩
  let n := MinimalRules.least ok ex 0 (by intros; omega)
  have h : ((stage A B n.val).find? test).isSome = true :=
    List.find?_isSome.mpr (List.any_eq_true.mp n.property.1)
  exact ⟨_,List.find?_some (Option.some_get h).symm⟩

def reverse (s : Data A B) : Data B A :=
  ⟨s.Q,s.P,s.l,s.k,by rw [Nat.add_comm]; exact s.h.flip⟩

def delta (s t : Data A B) := comp s (reverse t)

variable {E Q G : Type} [Lean.Grind.Ring E] {M : LoopGraph E Q G} {q : Q}

/-- Right action convention. If s represents xg and w represents xy,
then s followed by the inverse of t (representing x), followed by w,
represents xyg. Coverage concerns only paths from the source. -/
structure Reader (M : LoopGraph E Q G) (q : Q) (A : Mat d d) (B : Mat e e) where
  test : M.T q → Data A B → Bool
  liftable : ∀ x, (∃ n, M.Walk M.start x n) → ∃ t, test x t = true
  complete : ∀ t, ∃ x, (∃ n, M.Walk M.start x n) ∧ test x t = true
  splice : ∀ x g y t s w, test x t = true → test (M.act x g) s = true →
    test (M.act x y) w = true → test (M.act x (y*g)) (comp (delta s t) w) = true
  same : ∀ x u v, test x u = true → test x v = true → DenseImage.Agree u.iso v.iso

namespace Reader
variable [DecidableEq Q] (R : Reader M q A B) (h : M.sys.Reach q)

def read (g : U E) (p : Gen M.loops g) :=
  obtainData (R.test (M.act (M.chosen q h) g))
    (R.liftable _ ((M.coset h _).mpr ⟨g,p,rfl⟩))

def base := R.read h 1 .one

theorem base_ok : R.test (M.chosen q h) (R.base h).val = true := by
  have p := (R.base h).property
  exact (congrArg (fun x => R.test x (R.base h).val) (M.one _)).symm.trans p

theorem gen_letter (g : U E) (m : g ∈ FilteredOrbit.alphabet M.loops) :
    Gen M.loops g := by
  rcases List.mem_append.mp m with a|b
  · exact .letter a
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp b
  exact .inv (.letter p)

def changes : List (Data A A) :=
  (FilteredOrbit.alphabet M.loops).attach.map fun g =>
    delta (R.read h g.val (gen_letter (M:=M) _ g.property)).val (R.base h).val

theorem reachable {g : U E} (p : ImplicitOrbit.Generated (FilteredOrbit.alphabet M.loops) g) :
    ∃ t, R.test (M.act (M.chosen q h) g) t = true ∧
      ∃ w, w ⊆ ((R.base h).val.coset (R.changes h)).alphabet ∧
        Agrees (counts A) (count A) ((R.base h).val.coset (R.changes h)) w (chi t.iso) := by
  let t := (R.base h).val
  let gs := R.changes h
  induction p with
  | unit =>
    refine ⟨t,(R.base h).property,[],by simp,fun i hi lo _ => ?_⟩
    change Decision.Table.digit t.row i % i = chi t.iso i
    rw [t.read hi lo,Nat.mod_eq_of_lt (chi_bound _ (by omega))]
  | @next y a _ ha ih =>
    obtain ⟨v,hv,w,hw,ag⟩ := ih
    let s := R.read h a (gen_letter (M:=M) a ha)
    let z := delta s.val t
    have hz : z ∈ gs := List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach ..,rfl⟩
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hz
    let b : Coset.Letter := (j,false)
    have mem : b ∈ (t.coset gs).alphabet :=
      ((t.coset gs).mem_alphabet b).mpr (by simpa [Data.coset,b])
    have vec : (t.coset gs).vector b = z.row := by simp [Coset.vector,Data.coset,b,hj,eq]
    refine ⟨comp z v,R.splice _ _ _ _ _ _ (R.base_ok h) s.property hv,b::w,
      List.cons_subset.mpr ⟨mem,hw⟩,fun i hi lo miss => ?_⟩
    rw [Coset.total,vec,z.read hi lo]
    change ((t.coset gs).total i w + chi z.iso i) % i = _
    rw [← Nat.mod_add_mod,ag i hi lo miss,chi_ext _ _ (comp_act z v) (by omega),
      chi_comp _ _ (by omega),Nat.add_comm]

theorem covers : CosetLag.Covers (R.base h).val (R.changes h) := by
  intro V
  obtain ⟨v,ev⟩ := Data.covers V
  obtain ⟨x,walk,hv⟩ := R.complete v
  obtain ⟨g,p,rfl⟩ := (M.coset h x).mp walk
  obtain ⟨s,hs,w,hw,ag⟩ := R.reachable h (FilteredOrbit.generated_pair p).1
  refine ⟨w,hw,fun i hi lo miss => ?_⟩
  exact (ag i hi lo miss).trans ((R.same _ _ _ hs hv i ⟨hi,lo,miss⟩).trans
    (chi_ext _ _ ev (by omega)))

def packet : FilteredDecision.Packet A B :=
  if p : q ∈ M.visited then
    let r := (M.visited_iff q).mp p
    some ((R.base r).val,R.changes r)
  else none

theorem coverage : CosetLag.Coverage R.packet := by
  unfold packet
  split
  next p => exact R.covers _
  next p =>
    rintro ⟨U⟩
    obtain ⟨v,_⟩ := Data.covers U
    obtain ⟨x,⟨n,w⟩,_⟩ := R.complete v
    exact p ((M.visited_iff q).mpr (w.reachable.mp M.initial))

theorem exact_lag (x : Primitive A) (y : Primitive B) :
    Effective.bounded A B (CosetLag.budget R.packet) = true ↔ ∃ U : Iso A B, Compatible U :=
  CosetLag.packet_iff x y R.coverage

end Reader
end SFTDimension.TerminalReadout
