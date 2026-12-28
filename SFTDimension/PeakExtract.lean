import SFTDimension.PeakFrontier
import SFTDimension.PeakRaw
import SFTDimension.PeakBlock

/-! Recoverable certificates. At unrestricted endpoints search only
after Full.compare accepts. At cyclic endpoints a given feasible point
has an a priori finite list of factorizations to inspect. -/
namespace SFTDimension.Peak
open ArithMixReduce
variable {x y : Node} {w k b : Nat}

structure Cert (x y : Node) where
  steps : List Move
  ok : check src dst x y steps = true

def Cert.raw (c : Cert x y) := c.steps.map Move.raw

theorem Cert.valid (c : Cert x y) : rawCheck x.raw y.raw c.raw = true :=
  (rawCheck_iff _ _ _).mpr c.ok

def Cert.chain (c : Cert x y) : Chain x y c.steps.length :=
  compile c.steps x y c.ok

theorem Cert.conjugate (c : Cert x y) : Topology.Conjugate x.M y.M :=
  Topology.block_iff.mp ⟨c.chain.code⟩

def chooseWord (x y : Node) (ws : List (List Move))
    (ok : ws.any (check src dst x y) = true) :
    {c : Cert x y // c.steps ∈ ws} := by
  let l := (ws.find? (check src dst x y)).get (List.find?_isSome.mpr (List.any_eq_true.mp ok))
  have p : ws.find? (check src dst x y) = some l := (Option.some_get _).symm
  exact ⟨⟨l,List.find?_some p⟩,List.mem_of_find?_eq_some p⟩

theorem Cert.within {c : Cert x y} {m : Nat} (p : c.steps ⊆ catalog w m)
    (a : x.n ≤ w) (b : y.n ≤ w) : rawWithin w x.raw y.raw c.raw = true := by
  simp only [rawWithin,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]
  refine ⟨⟨a,b⟩,?_⟩
  intro t h
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp h
  exact size_of_mem (p i)

def extract (a : Cyclic x.M) (b : Cyclic y.M) (p : Fits x y w k) :
    {c : Cert x y // c.steps.length = k ∧ rawWithin w x.raw y.raw c.raw = true} := by
  have h := (Bool.and_eq_true _ _).mp ((exact_iff a b).mpr p)
  let t := chooseWord x y (words (moves x w) k) h.2
  exact ⟨t.val,word_length t.property,Cert.within (word_subset t.property) p.1 p.2.1⟩

def boxWords (b : Nat) :=
  (List.range (b+1)).flatMap (words (catalog b b))

def trial (x y : Node) (b : Nat) :=
  decide (x.n ≤ b ∧ y.n ≤ b) && (boxWords b).any (check src dst x y)

theorem eventually_trial (p : Steps x.M y.M k) : ∃ b, trial x y b = true := by
  obtain ⟨w,t⟩ := steps_fit p
  let f : Fits x y w k := t
  obtain ⟨m,r⟩ := catalog_eventually f.2.2
  let b := w+m+k
  have bigger : Fits x y b k := f.up (by unfold b;omega)
  have g : Walk (From (catalog b b)) x y k := by
    apply (r b (by unfold b;omega)).mono
    rintro _ _ ⟨u,mem,rfl,rfl⟩
    have le : w ≤ b := by unfold b;omega
    obtain ⟨d,p,r⟩ := List.mem_flatMap.mp mem
    obtain ⟨e,q,r⟩ := List.mem_flatMap.mp r
    refine ⟨u,List.mem_flatMap.mpr ⟨d,?_,List.mem_flatMap.mpr ⟨e,?_,r⟩⟩,rfl,rfl⟩
    · exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp p) (Nat.succ_le_succ le))
    · exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp q) (Nat.succ_le_succ le))
  obtain ⟨l,m,h⟩ := (words_iff src dst).mpr g
  refine ⟨b,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨bigger.1,bigger.2.1⟩,?_⟩⟩
  exact List.any_eq_true.mpr ⟨l,List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (by unfold b;omega),m⟩,h⟩

theorem trial_iff (x y : Node) :
    Shear.Full.compare x.M y.M = true ↔ ∃ b, trial x y b = true := by
  rw [Shear.Full.conjugate]
  constructor
  · intro p
    obtain ⟨F⟩ := Topology.block_iff.mpr p
    obtain ⟨_,h,_⟩ := AllSFT.quantitative F
    exact eventually_trial h
  · rintro ⟨b,p⟩
    exact (chooseWord x y (boxWords b) ((Bool.and_eq_true _ _).mp p).2).val.conjugate

def solve (x y : Node) : Option (Cert x y) :=
  if h : Shear.Full.compare x.M y.M = true then
    let m := MinimalRules.least (trial x y) ((trial_iff x y).mp h) 0 (by intros;omega)
    some (chooseWord x y (boxWords m.val) ((Bool.and_eq_true _ _).mp m.property.1).2).val
  else none

theorem solve_iff (x y : Node) :
    (solve x y).isSome = true ↔ Topology.Conjugate x.M y.M := by
  rw [←Shear.Full.conjugate,solve]
  split <;> simp_all

open RawMatrixDecision Signed
def start {d : Nat} (A : Rect d d) : Node := ⟨d,matrix A⟩
theorem start_raw {d : Nat} (A : Rect d d) : (start A).raw = ⟨d,A⟩ := by
  rw [start,Node.raw]
  simp only [read_matrix]

variable {d e : Nat} (A : Rect d d) (B : Rect e e)

def certificate : Option (List RawMove) := (solve (start A) (start B)).map Cert.raw

theorem certificate_spec :
    match certificate A B with
    | none => ¬ Topology.Conjugate (matrix A) (matrix B) ∧ ¬ SSE A B
    | some l => rawCheck ⟨d,A⟩ ⟨e,B⟩ l = true ∧ RawMatrixDecision.Chain A B l.length ∧
        Topology.Conjugate (matrix A) (matrix B) := by
  have z : (solve (start A) (start B)).isSome = true ↔ Topology.Conjugate (matrix A) (matrix B) :=
    solve_iff _ _
  unfold certificate
  cases h : solve (start A) (start B) with
  | none =>
    rw [h] at z
    have no := mt z.mpr (by simp)
    exact ⟨no,mt RawMatrixDecision.conjugate_iff.mpr no⟩
  | some c =>
    have r := c.valid
    rw [start_raw,start_raw] at r
    have t : RawMatrixDecision.Chain A B c.steps.length :=
      chain_iff.mpr (toSteps (L:=c.steps) (check_walk c.ok))
    exact ⟨r,by simpa only [Cert.raw,List.length_map] using t,c.conjugate⟩

#print axioms certificate_spec
#print axioms solve_iff
#print axioms extract
end SFTDimension.Peak
