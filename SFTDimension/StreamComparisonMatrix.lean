import SFTDimension.StreamBalancedEndpoint

/-! Read the *actual* polynomial presentation operators on the stream
board as coefficient matrices. Multiplication by a word on either
side is the exact analytic matrix multiplication. -/
namespace SFTDimension.StreamComparisonMatrix
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots SeriesInverse SeriesDeterminant
open LayerSymbol.Poly AnalyticStreamBridge OrderedWordEndpoint
open IntegralRounding (sum sum_zero sum_pick)
open Stream Stream.SeriesSlot
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r : {x : K // 0≤x}}

open Whitehead

def basisVec (j : Fin (d+2)) : Board d := ins (position j) scalar

def matrixOf (F : Hom (Board d) (Board d)) : M K (d+2) :=
    columns (fun j=>vector (F (basisVec j)))

theorem matrix_left (w : W (Fin (d+2))) (F : Hom (Board d) (Board d)) :
    matrixOf (K:=K) ((run (streamWord w)).f.comp F)=compose (readW r w).f (matrixOf F) := by
  unfold matrixOf
  rw [readW_action]
  congr 1; funext j
  exact streamWord_vector w _

open AddCommMonoid AddCommGroup

theorem vector_add (x y : Board d) (i : Fin (d+2)) (n : Nat) :
    vector (x+y) i n = vector x i n+vector y i n := code_add _ _ _ _

theorem vector_neg (x : Board d) (i : Fin (d+2)) (n : Nat) :
    vector (-x) i n = -vector x i n := by
  change (proj (position i) (-x)).atN n 0 = -((proj (position i) x).atN n 0)
  rw [Hom.neg]; rfl

theorem vector_power (x : Board d) (p n : Nat) (i : Fin (d+2)) :
    vector ((Board d).power p x) i n = if p≤n then vector x i (n-p) else 0 := by
  change (proj (position i) ((Board d).power p x)).atN n 0 = _
  rw [Hom.power,power_at]; rfl

theorem basis_proj (i j : Fin (d+2)) : proj (position i) (basisVec j)=if i=j then scalar else 0 := by
  by_cases e : i=j
  · subst j; rw [if_pos rfl]
    exact Stream.Physical.diagonal _ _
  · rw [if_neg e]
    exact proj_zero (fun t=>e (by simpa only [number_pos] using congrArg number t.symm)) _

theorem elementary_basis (i j k : Fin (d+2)) (p : Nat) (s : Bool) (ne : i≠j) :
    (run (streamWord (.e i j p s))).f (basisVec k) =
      if j=k then basisVec k + (if s then -((Board d).power p (basisVec i)) else (Board d).power p (basisVec i)) else basisVec k := by
  have ne' : position i≠position j := fun t=>ne (by simpa only [number_pos] using congrArg number t)
  by_cases e : j=k
  · subst k
    cases s <;> simp only [streamWord,run,letter,dif_neg ne',Bool.false_eq_true,if_false,if_true]
    · change basisVec j + ins (position i) (T.power p (proj (position j) (basisVec j))) = _
      rw [basis_proj,if_pos rfl,Hom.power]; rfl
    · change basisVec j + -(ins (position i) (T.power p (proj (position j) (basisVec j)))) = _
      rw [basis_proj,if_pos rfl,Hom.power]; rfl
  · cases s <;> simp only [streamWord,run,letter,dif_neg ne',Bool.false_eq_true,if_false,if_true,if_neg e]
    · change basisVec k + ins (position i) (T.power p (proj (position j) (basisVec k))) = _
      rw [basis_proj,if_neg e,Hom.zero,Hom.zero,AddCommMonoid.add_zero]
    · change basisVec k + -(ins (position i) (T.power p (proj (position j) (basisVec k)))) = _
      rw [basis_proj,if_neg e,Hom.zero,Hom.zero,neg_zero,AddCommMonoid.add_zero]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem column_shear (A : M K (d+2)) (i j : Fin (d+2)) (x : Nat → K) (u v : Fin (d+2)) (n : Nat) :
    compose A (shear i j x) u v n = A u v n + (if j=v then mul (A u i) x n else 0) := by
  rw [shear,mul_add_right,right_id]
  unfold add compose
  congr 1
  by_cases e : j=v
  · subst v; rw [if_pos rfl,←sum_pick i (mul (A u i) x n)]
    apply congrArg (sum (d+2)); funext k
    by_cases h : k=i
    · subst k; rw [show sparse i j x i j=x from funext (fun n=>if_pos ⟨rfl,rfl⟩),if_pos rfl]
    · rw [if_neg h]
      have eq : sparse i j x k j = fun _=>0 := funext (fun n=>if_neg (fun e=>h e.1))
      rw [eq,SeriesInverse.comm,zero_left]
  · rw [if_neg e]
    apply sum_zero; intro k
    have eq : sparse i j x k v=fun _=>0 := funext (fun n=>if_neg (fun h=>e h.2.symm))
    rw [eq,SeriesInverse.comm,zero_left]

theorem matrix_right (w : W (Fin (d+2))) (F : Hom (Board d) (Board d)) :
    matrixOf (K:=K) (F.comp (run (streamWord w)).f)=compose (matrixOf F) (readW r w).f := by
  induction w generalizing F with
  | one => exact (right_id _).symm
  | e i j p s =>
    by_cases ne : i=j
    · subst j; rw [readW,dif_pos rfl]
      change matrixOf (F.comp (run (.e (position i) (position i) p s)).f)=compose (matrixOf F) I
      cases s <;> simp only [run,letter,Bool.false_eq_true,if_false,if_true,right_id] <;> rfl
    · rw [readW,dif_neg ne]
      change matrixOf (F.comp (run (streamWord (.e i j p s))).f)=compose (matrixOf F) (shear i j (atom p s))
      funext a b n
      rw [column_shear,SeriesInverse.comm (matrixOf F a i) (atom p s),atom_scalar]
      change (vector (F ((run (streamWord (.e i j p s))).f (basisVec b))) a n : K) =
        (vector (F (basisVec b)) a n : K) + (if j=b then if p≤n then (if s then -(vector (F (basisVec i)) a (n-p):K) else (vector (F (basisVec i)) a (n-p):K)) else 0 else 0)
      rw [elementary_basis i j b p s ne]
      by_cases jb : j=b
      · rw [if_pos jb,if_pos jb,F.add,vector_add,Ring.intCast_add]
        congr 1
        cases s
        · rw [if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,F.power,vector_power]
          by_cases pn : p≤n <;> simp [pn] <;> grind
        · rw [if_pos rfl,if_pos rfl,F.neg,F.power,vector_neg,vector_power,Ring.intCast_neg]
          by_cases pn : p≤n <;> simp [pn] <;> grind
      · rw [if_neg jb,if_neg jb,Semiring.add_zero]
  | mul u v a b =>
    change matrixOf (F.comp (((run (streamWord u)).comp (run (streamWord v))).f))=
      compose (matrixOf F) (compose (readW r u).f (readW r v).f)
    rw [←mul_assocM,←a]
    exact (show matrixOf (F.comp (((run (streamWord u)).comp (run (streamWord v))).f)) = matrixOf ((F.comp (run (streamWord u)).f).comp (run (streamWord v)).f) from rfl).trans (b _)

/-- The actual intertwining of two supplied words on module operators
implies the exact analytic intertwining; no jet or norm inference. -/
theorem matrix_comparison (P Q : Hom (Board d) (Board d)) (u v : W (Fin (d+2)))
    (h : ∀ x, (run (streamWord u)).f (P x)=Q ((run (streamWord v)).f x)) :
    compose (matrixOf (K:=K) Q) (readW r v).f = compose (readW r u).f (matrixOf P) := by
  rw [←matrix_left,←matrix_right]
  funext i j n
  unfold matrixOf columns
  change (vector (Q ((run (streamWord v)).f (basisVec j))) i n : K) = (vector ((run (streamWord u)).f (P (basisVec j))) i n : K)
  rw [h]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- The basis read is a genuine polynomial matrix: there are finitely
many input columns and every output polynomial stream is finite. -/
theorem matrix_poly (F : Hom (Board d) (Board d)) : Polynomial (matrixOf (K:=K) F) := by
  have col (j : Fin (d+2)) : ∃ L, ∀ i n, L≤n → vector (F (basisVec j)) i n=0 := by
    let z := pack d (F (basisVec j))
    obtain ⟨k,hk⟩ := z.law
    refine ⟨k+1,?_⟩
    intro i n hn
    cases n with
    | zero => omega
    | succ n =>
      have eq := congrFun (hk n (by omega)) i
      exact eq
  have aux (l : List (Fin (d+2))) : ∃ L, ∀ i j n, j∈l → L≤n → vector (F (basisVec j)) i n=0 := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons j l ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨K,hK⟩ := col j
      refine ⟨K+L,?_⟩
      intro i j' n mem hn
      rcases List.mem_cons.mp mem with e|e
      · subst j'; exact hK i n (by omega)
      · exact hL i j' n e (by omega)
  obtain ⟨L,hL⟩ := aux (List.finRange (d+2))
  refine ⟨L,fun i j n hn=>?_⟩
  change (vector (F (basisVec j)) i n : K)=0
  rw [hL i j n (by simp) hn]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem matrix_integral (F : Hom (Board d) (Board d)) : AllIntegral (matrixOf (K:=K) F) :=
  fun i j n=>⟨vector (F (basisVec j)) i n,rfl⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem matrix_deep {F : Hom (Board d) (Board d)} (late : Delayed h F) :
    DeepMatrix h (matrixOf (K:=K) F) := by
  intro i j n hn
  obtain ⟨z,hz⟩ := late (basisVec j)
  have t := congrArg (proj (position i)).fn hz
  rw [Hom.sub,Hom.power] at t
  have a := congrArg (fun x : T => x.atN n 0) t
  dsimp only at a
  rw [power_at,if_neg (by omega)] at a
  change vector (F (basisVec j)) i n + -vector (basisVec j) i n=0 at a
  have eq : vector (F (basisVec j)) i n=vector (basisVec j) i n := by omega
  change (vector (F (basisVec j)) i n : K) = _
  rw [eq]
  have e : vector (basisVec j) i n = LayerSymbol.Poly.unit j i n := by
    unfold basisVec vector
    rw [ins_unit]
    have injPos : ∀ {i j : Fin (d+2)}, position i=position j ↔ i=j :=
      fun {i j}=>⟨fun h=>by simpa only [number_pos] using congrArg number h,congrArg _⟩
    simp [LayerSymbol.Poly.unit,injPos]
  rw [e]
  by_cases ij : i=j <;> by_cases nz : n=0 <;> simp [LayerSymbol.Poly.unit,SeriesInverse.unit,ij,nz] <;> grind

/-- Extend a presentation operator by the unchanged two stream slots. -/
def boardOp (F : Hom (M d) (M d)) : Hom (Board d) (Board d) :=
  ⟨fun x=>(F x.1,x.2.1,x.2.2),fun _ _=>Prod.ext (F.add _ _) rfl,fun _=>Prod.ext (F.time _) rfl⟩

theorem boardOp_delayed {F : Hom (M d) (M d)} (late : Delayed h F) : Delayed h (boardOp F) := by
  intro x
  exact cong_direct (late x.1) (Cong.refl _ x.2)

theorem boardOp_auto (A : Auto (M d)) : boardOp A.f=(transfer (Precision.padded T A)).f := rfl

/-- Both certificate words from the balanced relative comparison now
satisfy an actual polynomial matrix equation in the analytic model. -/
theorem balanced_matrix {W X : Space} {P : Presentation (M d) W} {Q : Presentation (M d) X} {φ : Hom W X}
    (a : CrossPresentationDefect.Comparison P Q φ h) (hh : 1≤h)
    (zero : Precision.Normal T h a.defect) :
    let P' := StreamBalancedEndpoint.packedPres (d:=d) (e:=d) P.stable
    let Q' := StreamBalancedEndpoint.packedPres (d:=d) (e:=d) Q.stable
    let F : M K (d+d+2) := matrixOf (boardOp P'.F)
    let G : M K (d+d+2) := matrixOf (boardOp Q'.F)
    Polynomial F ∧ Polynomial G ∧ AllIntegral F ∧ AllIntegral G ∧ DeepMatrix 1 F ∧ DeepMatrix 1 G ∧
    ∃ (l w : LayerSymbol.Poly.W (Fin (d+d+2))),
      Rel (h-1) false l 1 ∧ Rel (h-1) false w 1 ∧
      compose G (readW r w).f = compose (readW r l).f F := by
  intro P' Q' F G
  refine ⟨matrix_poly _,matrix_poly _,matrix_integral _,matrix_integral _,
    matrix_deep (boardOp_delayed P'.normalized),matrix_deep (boardOp_delayed Q'.normalized),?_⟩
  obtain ⟨link,act,l,w,el,ew,rl,rw⟩ := StreamBalancedEndpoint.cross_certificates a hh zero
  refine ⟨l,w,rl,rw,matrix_comparison _ _ l w ?_⟩
  intro x
  rw [el,ew,←boardOp_auto,←boardOp_auto]
  exact Prod.ext (link x.1) rfl

#print axioms matrix_comparison
#print axioms balanced_matrix
end SFTDimension.StreamComparisonMatrix
