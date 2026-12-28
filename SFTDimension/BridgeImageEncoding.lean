import SFTDimension.BridgeUnpad
import SFTDimension.BridgeDecompose
import SFTDimension.BridgeProducts
import SFTDimension.MarkedImageEncoding

/-! Positive bridge encoding of a specified dimension action. The
semisimple stable Sylvester step and extraction of the two diagonal
products are described in UNMARKED-BRIDGE-IMAGE-ENCODING-2026-12-24.md. -/
namespace SFTDimension.BridgeImageEncoding
open Bridge BridgeTransport BridgeEnds BridgeUnpad BridgeDecompose Bipartite Dim
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

def source (A : Mat d d) := upper A (Mat.id d) A

def target (A : Mat d d) (R : Mat d e) (B : Mat e e) := upper A R B

/-- Realizing the specified map suffices, with no spectral hypothesis. -/
theorem realized_bridge {U : Iso A B} {k : Nat} (rep : Represents U.act R k)
    (h : Path A B U.act) : Strong (source A) (target A R B) := by
  obtain ⟨t,p⟩ := (path_iff_product rep).mp h
  have x := BridgeProducts.right p A (Mat.id d)
  have y := BridgeProducts.right (Product.power B t) A R
  rw [id_times] at x
  exact x.trans y.symm

/-- Once a comparison of the two diagonal products has been made exact
at a common integral stage, the desired specified action, not merely
some action between the endpoints, is induced by a positive path. -/
theorem reverse_aligned {D : Mat d d} {E : Mat d e} {U : Iso A B} {k n : Nat}
    (rep : Represents U.act R k) (pD : Product A A D) (pE : Product A B E)
    (h : (D.thenM R).thenM (B.pow n) = E.thenM (B.pow n)) : Path A B U.act := by
  obtain ⟨u,p,hu⟩ := pD.path_rep
  obtain ⟨V,hV,q⟩ := p.inverse
  have rp : Represents (U.act ∘ u) (D.thenM R) k := by
    simpa only [Nat.zero_add] using hu.comp rep
  have g : Represents (U.act ∘ u) (E.thenM (B.pow n)) (k+n) := h ▸ rp.pad n
  have r := (pE.append (Product.power B n)).realizes g
  have tr := q.append r
  have he : (U.act ∘ u) ∘ V.inv = U.act := by
    funext x
    change U.act (u (V.inv x)) = U.act x
    rw [←hV,V.right]
  rwa [he] at tr

/-- Extract the exact off-diagonal identity from the total intertwiner.
This is the input to the stable Sylvester argument. -/
theorem off_diagonal {D : Mat d d} {T E : Mat d e}
    (h : (source A).thenM (upper D T E) = (upper D T E).thenM (target A R B)) :
    plus (A.thenM T) E = plus (D.thenM R) (T.thenM B) := by
  unfold source target at h
  rw [product,product,id_times] at h
  exact (upper_injective h).2.1

/-- Stable integral Sylvester condition. The mathematical note proves
it from semisimple stable rational time. Stating this predicate does
not itself assert any spectral theorem in Lean. -/
def StableSylvester (A : Mat d d) (B : Mat e e) : Prop :=
    ∀ (D : Mat d d) (T E R : Mat d e),
      (∀ x, D (A x) = A (D x)) →
      (∀ x, E (A x) = B (E x)) →
      (∀ x, R (A x) = B (R x)) →
      plus (A.thenM T) E = plus (D.thenM R) (T.thenM B) →
      ∃ n, (D.thenM R).thenM (B.pow n) = E.thenM (B.pow n)

/-- Full reverse implication with precisely the supplied diagonal
products and spectral hypothesis. Existing bridge transport and
unpadding extract these products from a two-block SSE. -/
theorem reverse_sylvester {D : Mat d d} {T E : Mat d e} {U : Iso A B} {k : Nat}
    (rep : Represents U.act R k) (pD : Product A A D) (pE : Product A B E)
    (commR : ∀ x, R (A x) = B (R x)) (sp : StableSylvester A B)
    (h : (source A).thenM (upper D T E) = (upper D T E).thenM (target A R B)) :
    Path A B U.act := by
  obtain ⟨_,_,hd⟩ := BridgeProducts.shift_equivalence pD
  obtain ⟨_,_,he⟩ := BridgeProducts.shift_equivalence pE
  obtain ⟨n,eq⟩ := sp D T E R hd.forward he.forward commR (off_diagonal h)
  exact reverse_aligned rep pD pE eq


private theorem powers_upper {f : Nat} (P : Mat d d) (X : Mat d f)
    (Q : Mat f f) (n : Nat) : ∃ T, (upper P X Q).pow n = upper (P.pow n) T (Q.pow n) := by
  induction n with
  | zero =>
    refine ⟨zero d f, Mat.ext (funext fun x => ?_)⟩
    funext j
    cases j using Fin.addCases with
    | left j => simp [Mat.pow,Mat.id,upper,top,cat]
    | right j => simp [Mat.pow,Mat.id,upper,bot,cat,zero]
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨plus ((P.pow n).thenM X) (T.thenM Q),?_⟩
    change ((upper P X Q).pow n).thenM (upper P X Q) = _
    rw [hT,product]
    rfl

/-- The nonempty proper sink remains the sink after arbitrary product
transport, with arbitrary transient intermediate presentations. -/
theorem transported_sink {f g : Nat} {P : Mat d d} {X : Mat d e} {Q : Mat e e}
    {P' : Mat f f} {Y : Mat f g} {Q' : Mat g g}
    {W : Mat (d+e) (f+g)} {V : Mat (f+g) (d+e)} {m : Nat}
    {q : Fin (f+g) → Bool}
    (hp : Primitive P) (hq : Primitive Q) (hp' : Primitive P') (hq' : Primitive Q')
    (hy : BridgeGrowth.PositiveEntry Y) (closed : Closed q (upper P' Y Q'))
    (cw : Carries (down d e) q W) (cv : Carries q (down d e) V)
    (se : SE (upper P X Q) (upper P' Y Q') W V m) : q=down f g := by
  obtain ⟨T,hT⟩ := powers_upper P X Q m
  have eq : W.thenM V = (upper P X Q).pow m := Mat.ext (funext se.rs)
  let i : Fin e := ⟨0,hq.1⟩
  let j : Fin d := ⟨0,hp.1⟩
  obtain ⟨i',hi'⟩ := MarkedImageEncoding.nonzero_row hq m i
  obtain ⟨j',hj'⟩ := BridgeProducts.column hp (Product.power P m) j
  have inEdge : 0 < mult (W.thenM V) (i.natAdd d) (i'.natAdd d) := by
    rw [eq,hT,br]; exact hi'
  have outEdge : 0 < mult (W.thenM V) (j'.castAdd e) (j.castAdd e) := by
    rw [eq,hT,tl]; exact hj'
  let a : Arrow (W.thenM V) := ⟨i.natAdd d,i'.natAdd d,⟨0,inEdge⟩⟩
  let b : Arrow (W.thenM V) := ⟨j'.castAdd e,j.castAdd e,⟨0,outEdge⟩⟩
  let u := unpack rfl a
  let v := unpack rfl b
  have someIn : ∃ j, q j=true := by
    refine ⟨u.left.dst, cw u.left.src _ ?_ (Nat.zero_lt_of_lt u.left.copy.isLt)⟩
    rw [(fields rfl a).1]; simp [a]
  have someOut : ∃ j, q j≠true := by
    refine ⟨v.right.src,fun h => ?_⟩
    have he := cv _ _ h (Nat.zero_lt_of_lt v.right.copy.isLt)
    rw [(fields rfl b).2] at he
    simp [b] at he
  exact BridgeEnds.unique hp' hq' hy closed someIn someOut

/-- The claimed diagonal-product extraction, for arbitrary SSE of the
two-block endpoints. No geometric plaque identification is needed. -/
theorem extract {X : Mat d d} {Y : Mat d e}
    (ha : Primitive A) (hb : Primitive B) (hy : BridgeGrowth.PositiveEntry Y)
    (h : Strong (upper A X A) (upper A Y B)) :
    ∃ (D : Mat d d) (T E : Mat d e), Product A A D ∧ Product A B E ∧
      (upper A X A).thenM (upper D T E) = (upper D T E).thenM (upper A Y B) := by
  obtain ⟨W,p⟩ := Strong.product h
  obtain ⟨q,hq,cw,masks,V,m,se,cv⟩ := transport p (down d d) (down_closed A X A)
  have he := transported_sink ha ha ha hb hy hq cw cv se
  subst q
  have low (i : Fin d) (j : Fin d) : mult W (i.natAdd d) (j.castAdd e)=0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have g := cw _ _ (down_right i) pos
    rw [down_left] at g
    contradiction
  let D := block W (fun i : Fin d => i.castAdd d) (fun j : Fin d => j.castAdd e)
  let T := block W (fun i : Fin d => i.castAdd d) (fun j : Fin e => j.natAdd d)
  let E := block W (fun i : Fin d => i.natAdd d) (fun j : Fin e => j.natAdd d)
  have W_eq : W=upper D T E := by
    apply mult_ext
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · rw [tl, block_mult]
    · rw [tr, block_mult]
    · rw [bl, low]
    · rw [br, block_mult]
  rw [W_eq] at masks
  obtain ⟨pD,pE⟩ := unpad masks
  refine ⟨D,T,E,pD,pE,?_⟩
  rw [←W_eq]
  exact Mat.ext (funext se.forward)

/-- Full reduction conditional only on the explicitly stated stable
Sylvester lemma (proved mathematically for semisimple stable time). -/
theorem bridge_iff {U : Iso A B} {S : Mat e d} {k l : Nat}
    (ha : Primitive A) (hb : Primitive B) (rep : Represents U.act R k)
    (se : SE A B R S (k+l)) (sp : StableSylvester A B) :
    Strong (source A) (target A R B) ↔ Path A B U.act := by
  constructor
  · intro h
    let i : Fin d := ⟨0,ha.1⟩
    obtain ⟨j,hj⟩ := MarkedImageEncoding.forward_nonzero ha se i
    obtain ⟨D,T,E,pD,pE,eq⟩ := extract ha hb ⟨i,j,hj⟩ h
    exact reverse_sylvester rep pD pE se.forward sp eq
  · exact realized_bridge rep

end SFTDimension.BridgeImageEncoding
