import SFTDimension.StreamNormalEndpoint
import SFTDimension.CrossPresentationLift

/-! Concrete balanced comparison endpoint words with one shared
normal-class condition; packing a product of two free stream modules
preserves actual presentation maps and exact word actions. -/
namespace SFTDimension.StreamBalancedEndpoint
open Whitehead PresentationModel Precision Interpolate
open Lean.Grind AddCommMonoid AddCommGroup
open Stream Stream.SeriesSlot
variable {d e h : Nat}

def packAt (d e : Nat) (z : direct (M d) (M e)) : M (d+e) where
  atN n := Fin.addCases (fun i=>z.1.atN n i) (fun j=>z.2.atN n j)
  law := by
    obtain ⟨k,hk⟩ := z.1.law
    obtain ⟨l,hl⟩ := z.2.law
    refine ⟨k+l,?_⟩
    intro n hn; funext i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact congrFun (hk n (by omega)) i
    | right i =>
      rw [Fin.addCases_right]
      exact congrFun (hl n (by omega)) i

def packPair (d e : Nat) : Hom (direct (M d) (M e)) (M (d+e)) where
  fn := packAt d e
  add x y := by
    apply PresentationModel.ext
    intro n; funext i
    change (packAt d e (x+y)).atN n i=(packAt d e x).atN n i+(packAt d e y).atN n i
    cases i using Fin.addCases <;> simp only [packAt,Fin.addCases_left,Fin.addCases_right] <;> rfl
  time x := by
    apply PresentationModel.ext
    intro n; funext i
    cases n with
    | zero =>
      change (packAt d e ((direct (M d) (M e)).t x)).atN 0 i=0
      cases i using Fin.addCases <;> simp only [packAt,Fin.addCases_left,Fin.addCases_right] <;> rfl
    | succ n =>
      change (packAt d e ((direct (M d) (M e)).t x)).atN (n+1) i=(packAt d e x).atN n i
      cases i using Fin.addCases <;> simp only [packAt,Fin.addCases_left,Fin.addCases_right] <;> rfl

def unpackPair (d e : Nat) : Hom (M (d+e)) (direct (M d) (M e)) where
  fn z := (bundle (fun i=>get (Fin.castAdd e i) z),bundle (fun j=>get (Fin.natAdd d j) z))
  add x y := by
    apply Prod.ext <;> apply PresentationModel.ext <;> intro n <;> funext i <;> rfl
  time x := by
    apply Prod.ext <;> apply PresentationModel.ext <;> intro n <;> funext i <;> cases n <;> rfl

theorem unpack_pack (z : direct (M d) (M e)) : unpackPair d e (packPair d e z)=z := by
  apply Prod.ext <;> apply PresentationModel.ext <;> intro n <;> funext i
  · change (packAt d e z).atN n (Fin.castAdd e i)=z.1.atN n i
    simp only [packAt,Fin.addCases_left]
  · change (packAt d e z).atN n (Fin.natAdd d i)=z.2.atN n i
    simp only [packAt,Fin.addCases_right]

theorem pack_unpack (z : M (d+e)) : packPair d e (unpackPair d e z)=z := by
  apply PresentationModel.ext
  intro n; funext i
  cases i using Fin.addCases with
  | left i =>
    change (packAt d e (unpackPair d e z)).atN n (Fin.castAdd e i)=z.atN n (Fin.castAdd e i)
    simp only [packAt,Fin.addCases_left]; rfl
  | right j =>
    change (packAt d e (unpackPair d e z)).atN n (Fin.natAdd d j)=z.atN n (Fin.natAdd d j)
    simp only [packAt,Fin.addCases_right]; rfl

def packedAuto {d e : Nat} (U : Auto (direct (M d) (M e))) : Auto (M (d+e)) where
  f := (packPair d e).comp (U.f.comp (unpackPair d e))
  g := (packPair d e).comp (U.g.comp (unpackPair d e))
  left z := by simp only [Hom.comp_fn,unpack_pack,U.left,pack_unpack]
  right z := by simp only [Hom.comp_fn,unpack_pack,U.right,pack_unpack]

theorem packed_mul {U V : Auto (direct (M d) (M e))} :
    packedAuto (U.comp V)=(packedAuto U).comp (packedAuto V) := by
  apply auto_ext; intro z
  simp only [packedAuto,Auto.comp,Hom.comp_fn,unpack_pack]

theorem packed_normal {U : Auto (direct (M d) (M e))} (n : Normal T h U) :
    Normal T h (packedAuto U) := by
  induction n with
  | one =>
    rw [show packedAuto (ident (direct (M d) (M e)))=ident _ from auto_ext pack_unpack]
    exact .one
  | root u v zero eq =>
    exact .root ((packPair d e).comp u) (v.comp (unpackPair d e))
      (by intro x; simp only [Hom.comp_fn,unpack_pack,zero])
      (by intro x; simp only [packedAuto,Hom.comp_fn,eq,Hom.add,pack_unpack])
  | mul _ _ i j => rw [packed_mul]; exact i.mul j

variable {W X : Space}

def packedPres (P : Presentation (direct (M d) (M e)) W) : Presentation (M (d+e)) W where
  F := (packPair d e).comp (P.F.comp (unpackPair d e))
  π := P.π.comp (unpackPair d e)
  inj := by
    intro x y he
    have eq := congrArg (unpackPair d e).fn he
    simp only [Hom.comp_fn,unpack_pack] at eq
    simpa only [pack_unpack] using congrArg (packPair d e).fn (P.inj eq)
  onto := by
    intro w; obtain ⟨x,hx⟩ := P.onto w
    exact ⟨packPair d e x,by rw [Hom.comp_fn,unpack_pack,hx]⟩
  exactAt x := by
    rw [Hom.comp_fn,P.exactAt]
    constructor
    · rintro ⟨y,eq⟩
      exact ⟨packPair d e y,by simp only [Hom.comp_fn,unpack_pack,eq,pack_unpack]⟩
    · rintro ⟨z,eq⟩
      refine ⟨unpackPair d e z,?_⟩
      simpa only [Hom.comp_fn,unpack_pack] using congrArg (unpackPair d e).fn eq
  normalized x := by
    have eq := congr_image (packPair d e) (P.normalized (unpackPair d e x))
    rw [pack_unpack] at eq
    exact eq

theorem packed_link {P : Presentation (direct (M d) (M e)) W}
    {Q : Presentation (direct (M d) (M e)) X} {U V : Auto (direct (M d) (M e))}
    (old : ∀ x, U.f (P.F x)=Q.F (V.f x)) :
    ∀ x, (packedAuto U).f ((packedPres P).F x)=(packedPres Q).F ((packedAuto V).f x) := by
  intro x
  simp only [packedAuto,packedPres,Hom.comp_fn,unpack_pack,old]

theorem packed_quotient {P : Presentation (direct (M d) (M e)) W}
    {Q : Presentation (direct (M d) (M e)) X} {U : Auto (direct (M d) (M e))}
    {φ : Hom W X} (act : ∀ x, Q.π (U.f x)=φ (P.π x)) :
    ∀ x, (packedPres Q).π ((packedAuto U).f x)=φ ((packedPres P).π x) := by
  intro x
  simp only [packedAuto,packedPres,Hom.comp_fn,unpack_pack,act]

/-! A concrete pair of high precision word certificates for a cross lift,
assuming one invariant relative normal-class obstruction vanishes. -/
theorem cross_certificates {P : Presentation (M d) W} {Q : Presentation (M d) X} {φ : Hom W X}
    (a : CrossPresentationDefect.Comparison P Q φ h) (hh : 1≤h)
    (zero : Normal T h a.defect) :
    let L := packedAuto (pair a.L a.R.inv)
    let R := packedAuto (pair a.R a.R.inv)
    let P' := packedPres (d:=d) (e:=d) P.stable
    let Q' := packedPres (d:=d) (e:=d) Q.stable
    (∀ x, L.f (P'.F x)=Q'.F (R.f x)) ∧
    (∀ x, Q'.π (L.f x)=φ (P'.π x)) ∧
    ∃ (l r : LayerSymbol.Poly.W (Fin (d+d+2))),
      run (AnalyticStreamBridge.streamWord l)=transfer (padded T L) ∧
      run (AnalyticStreamBridge.streamWord r)=transfer (padded T R) ∧
      LayerSymbol.Poly.Rel (h-1) false l 1 ∧ LayerSymbol.Poly.Rel (h-1) false r 1 := by
  intro L R P' Q'
  obtain ⟨act,related⟩ := a.exact_balanced
  refine ⟨packed_link related,packed_quotient act,?_⟩
  have split : Split T (M d) := split_identity (basis (Z d)) (basis (Z 1))
  have nl : Normal T h L := packed_normal zero
  have nr : Normal T h R := packed_normal (diagonal (regularFree (Z d)) split a.lateR)
  obtain ⟨l,le,lc⟩ := StreamNormalEndpoint.normal_certificate nl hh
  obtain ⟨r,re,rc⟩ := StreamNormalEndpoint.normal_certificate nr hh
  exact ⟨l,r,le,re,lc,rc⟩

#print axioms cross_certificates
end SFTDimension.StreamBalancedEndpoint
