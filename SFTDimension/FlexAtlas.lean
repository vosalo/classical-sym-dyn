import SFTDimension.FlexPreparation
import SFTDimension.FlexSaturate

/-! Reduction from global exact coverage to normalization of pairs of
gauges with short independent vectors. The proof uses the executable
graph height unchanged, including the factor K in neighboring minima. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable (L : Frame T a p)

def BasisAt (A : Lat m) (K : Nat) (g : Gauge m) (F : U (End m)) :=
  pull F.val=A ∧ Short F (AtlasHeight.basis m K) g

def Allowed (p : Node m (count T)) (K : Nat) (A : Lat m) (F : U (End m)) :=
  ∃ g, Ready (T:=T) p K A (outer m K) g ∧ BasisAt A K g F

theorem BasisAt.fit {D : Nat} (b : BasisAt A K g F)
    (k : 0<K) (e : Ready (T:=T) p K A D g) (le : D ≤ AtlasHeight.reciprocal m K) :
    Fit (T:=T) p K g F := by
  refine ⟨k,e.control,?_,b.2⟩
  rw [b.1]; exact e.lower.weaken le

theorem endpoint_allowed (u : Arrow E p q) (e : weight q ≤ K) (k : 0<K) :
    Allowed (T:=T) p K (pull u.unit.val) u.unit :=
  ⟨_,(endpoint_ready u e).weaken (outer_pos _ k),rfl,endpoint_short _ k⟩

include L in
theorem realize_basis (ha : used v A) (z : Spanned A K g) :
    ∃ (q : Node m (count T)) (u : Arrow E p q), BasisAt A K g u.unit := by
  obtain ⟨F,i,f⟩ := z
  obtain ⟨G,t,b⟩ := L.saturate ha i f
  obtain ⟨q,u,e⟩ := L.chart_lift ha G t
  exact ⟨q,u,e.symm ▸ (show BasisAt A K g G from ⟨t,b⟩)⟩

theorem BasisAt.adapt (b : BasisAt A K g F) (k : 0<K)
    (t : ∀ x,A x→g.len x≤(AtlasHeight.basis m K:Rat)→h.len x≤1) :
    BasisAt A K h F := by
  refine ⟨b.1,fun i=>Rat.le_trans (t _ (b.1 ▸ basis_in_pull F i) (b.2 i)) ?_⟩
  simpa using Rat.natCast_le_natCast.mpr (show 1≤AtlasHeight.basis m K from basis_pos m k)

theorem normalized_mesh (d : 0<m) (k : 0<K) (ha : used v A)
    (z : Normalize (T:=T) p K A)
    {q r : Node m (count T)} (x : Arrow E p q) (y : Arrow E p r)
    (hx : Allowed (T:=T) p K A x.unit) (hy : Allowed (T:=T) p K A y.unit) :
    (L.graph (height m K)).Mesh ⟨q,x⟩ ⟨r,y⟩ := by
  obtain ⟨g,b,c⟩ := hx
  obtain ⟨h,t,w⟩ := hy
  obtain ⟨j,hj,f,ok,near,l,r'⟩ := z _ _ (outer_pos m k) (basis_pos m k) g h b t
  let M := L.graph (height m K)
  let pred (i : Nat) (x : M.Node) :=
    BasisAt A K (f i) (show Arrow (End.encoding m) p x.1 from x.2).unit
  refine .inr ⟨j,hj,pred,c.adapt k l,w.adapt k r',?_,?_⟩
  · intro i hi
    obtain ⟨q,u,hu⟩ := L.realize_basis ha (ok i (by omega)).2
    exact ⟨⟨q,u⟩,hu⟩
  · rintro i hi ⟨q,u⟩ ⟨s,w⟩ a b
    change BasisAt A K (f i) (show Arrow (End.encoding m) p q from u).unit at a
    change BasisAt A K (f (i+1)) (show Arrow (End.encoding m) p s from w).unit at b
    exact metric_step L (u:=u) (v:=w)
      (a.fit k (ok i (by omega)).1 (outer_bound d k))
      (b.fit k (ok (i+1) hi).1 (outer_bound d k)) (a.1.trans b.1.symm) (near i hi)

include L in
theorem adjacent_lower (adj : Adjacent ((E).time p) A B) (e : Ready (T:=T) p K A (gap m K) g) :
    Ready (T:=T) p K B (outer m K) g := by
  refine ⟨e.proper,e.control,?_⟩
  intro x hx ne
  have t := e.lower _ (adj.2 x hx) (nonzero_image L.unit ne)
  rw [outer,Rat.natCast_mul,Rat.mul_assoc]
  exact Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left (e.control.time x) Rat.natCast_nonneg)

theorem normalized_bridge (d : 0<m) (k : 0<K) (e : weight p≤K)
    (ha : used v A) (hb : used v B)
    (z : Normalize (T:=T) p K A) (adj : Adjacent ((E).time p) A B) :
    ∃ (q r : Node m (count T)) (x : Arrow E p q) (y : Arrow E p r),
      Allowed (T:=T) p K A x.unit ∧ Allowed (T:=T) p K B y.unit ∧
      (L.graph (height m K)).Transition ⟨q,x⟩ ⟨r,y⟩ ∧
      (L.graph (height m K)).Transition ⟨r,y⟩ ⟨q,x⟩ := by
  obtain ⟨g,hg⟩ := L.used_ready e ha
  obtain ⟨_,_,f,hf,_⟩ := z 1 1 (by decide) (by decide) g g hg hg
  obtain ⟨h,s⟩ := hf 0 (Nat.zero_le _)
  rw [Nat.mul_one,Nat.mul_one] at h
  have t := L.adjacent_lower adj h
  have w := h.weaken (show gap m K≤outer m K by
    simpa [outer] using Nat.mul_le_mul_left (gap m K) (show 1≤K from k))
  obtain ⟨q,x,hx⟩ := L.realize_basis ha s
  have sb : Spanned B K (f 0) := by
    obtain ⟨F,j,b⟩ := s
    exact ⟨F,fun i=>adj.1 _ (j i),b⟩
  obtain ⟨r,y,hy⟩ := L.realize_basis hb sb
  refine ⟨q,r,x,y,⟨_,w,hx⟩,⟨_,t,hy⟩,?_⟩
  apply metric_bridge L (u:=x) (v:=y) (hx.fit k w (outer_le d k)) (hy.fit k t (outer_le d k))
  rwa [hx.1,hy.1]

theorem normalized_walk (d : 0<m) (k : 0<K) (e : weight p≤K) (e' : weight s≤K)
    (z : ∀ A, used v A → Normalize (T:=T) p K A) :
    ∃ r, (L.graph (height m K)).Walk (L.graph (height m K)).start v r := by
  let h : LocalGeometry L (height m K) v := {
    eligible := fun A x=>Allowed (T:=T) p K A (show Arrow (End.encoding m) p x.1 from x.2).unit
    origin := endpoint_allowed (Arrow.id p) e k
    goal := endpoint_allowed v e' k
    mesh := by
      rintro A ha ⟨q,x⟩ ⟨r,y⟩
      exact L.normalized_mesh d k ha (z A ha) x y
    bridge := by
      intro A B ha hb adj
      obtain ⟨q,r,x,y,hx,hy,u,w⟩ := L.normalized_bridge d k e ha hb (z A ha) adj
      exact ⟨⟨q,x⟩,⟨r,y⟩,hx,hy,u,w⟩ }
  exact h.walk

theorem zero_walk (v : Arrow E p s) (b : Nat) (d : m=0) :
    ∃ r, (L.graph b).Walk (L.graph b).start v r := by
  have sm (D : ZMat m m) : small b D := by intro i; have := i.isLt; omega
  have eq : pull (Arrow.id p : Arrow (End.encoding m) p p).unit.val = pull v.unit.val := by
    have e : (Arrow.id p : Arrow (End.encoding m) p p).unit.val=v.unit.val := by
      apply End.eq_basis; intro i; have := i.isLt; omega
    rw [e]
  have tr := same_lattice L b (Arrow.id p) v eq (sm _) (sm _) ⟨sm _,fun _=>sm _⟩
  obtain ⟨w,sub,eq,he⟩ := ((L.graph b).attained_iff v).mp
    (tr.advance (L.graph b).attained_root)
  exact ⟨w.length,he ▸ (L.graph b).directed_end w sub eq⟩

theorem cover_of_normalize (z : 0<m → ∀ v : Arrow E p q, ∀ A, used v A →
    Normalize (T:=T) p (2+weight p+weight q) A) :
    L.Covers (atlasBound p q) q := by
  intro v
  by_cases d : 0<m
  · exact L.normalized_walk d (by omega) (by omega) (by omega) (z d v)
  · exact L.zero_walk v _ (by omega)
end SFTDimension.ClockTrace.Flex.Frame
