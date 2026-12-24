import CompressionPath
import CompressionCharacter
import CompressionCongruence

/-! # Local path witnesses for a compressed map

Transport the source to the target first, so that every subsequent
inclusion acts as the identity of the common inverse-time union.
-/

namespace SFTDimension.Compression
open LatticePath

variable {X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
    {T : AddAut X} {U : AddAut Y} {D : Node T} {E : Node U}
    {f : X ≃+ Y}

/-- Source lattice, in target coordinates. -/
def transport (ft : Function.Semiconj f T U) (D : Node T) : Node U :=
  ⟨D.val.map f.toAddMonoidHom, by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨T x,D.property x hx,ft x⟩⟩

theorem Generated.transport (ft : Function.Semiconj f T U) (hd : Generated D) :
    Generated (Compression.transport ft D) := by
  obtain ⟨F,hF⟩ := hd
  refine ⟨F.map f.toEquiv.toEmbedding,?_⟩
  rw [Finset.coe_map]
  change AddSubgroup.closure (f.toAddMonoidHom '' (F : Set X)) = D.val.map f.toAddMonoidHom
  rw [← AddMonoidHom.map_closure,hF]

theorem carries_transport (ft : Function.Semiconj f T U) (D : Node T) :
    Carries D.val (transport ft D).val f := by
  intro x
  constructor
  · rintro ⟨z,hz,he⟩
    exact f.injective he ▸ hz
  · exact fun hx => ⟨x,hx,rfl⟩

/-- A witness is a path, with edge legality part of its type. -/
abbrev Witness (s : Submonoid ℕ) (D : Node T) (E : Node U)
    (ft : Function.Semiconj f T U) :=
  Path (system U) (extend s (transport ft D)) (extend s E)

theorem carries_iff_eq {M : AddSubgroup X} {N P : AddSubgroup Y}
    (hf : Carries M N f) : Carries M P f ↔ N = P := by
  constructor
  · intro hg
    apply AddSubgroup.ext
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact (hf x).trans (hg x).symm
  · rintro rfl
    exact hf

theorem witness_carries {s : Submonoid ℕ} {ft : Function.Semiconj f T U}
    (p : Witness s D E ft) :
    Carries (sat s (unionTime D.property)) (sat s (unionTime E.property)) f := by
  apply (carries_iff_eq (((carries_transport ft D).limits D.property (transport ft D).property ft).saturate s)).mpr
  rw [sat_unionTime, sat_unionTime]
  exact path_equal p

theorem witness_iff (s : Submonoid ℕ) (hd : Generated D) (he : Generated E)
    (ft : Function.Semiconj f T U) :
    Nonempty (Witness s D E ft) ↔
      Carries (sat s (unionTime D.property)) (sat s (unionTime E.property)) f := by
  rw [carries_iff_eq (((carries_transport ft D).limits D.property (transport ft D).property ft).saturate s)]
  exact path_iff s (hd.transport ft) he

/-- The arithmetic soundness statement with the two sets of *paths*
as inputs. No direct-limit test is required in its hypotheses. -/
theorem witness_sound {B l : ℕ} {R Γ : ℕ → AddAut Y} {h : X ≃+ Y}
    (ht : Function.Semiconj h T U) (rt : ∀ i < l, Commute (R i) U)
    (hc : Compatible R Γ l) (hl : Γ l = 1)
    (dh : Clears B D.val E.val h) (dr : ∀ i < l, Clears B E.val E.val (R i))
    {ft : Function.Semiconj (h.trans (Γ 0)) T U}
    {st : ∀ i < l, Function.Semiconj (step R Γ i : AddAut Y) U U}
    (p : Witness (primeTo B) D E ft) (q : ∀ i, ∀ hi : i < l, Witness (primeTo B) E E (st i hi)) :
    Function.Semiconj (h.trans (dyadic R l)) T U ∧
    Carries (unionTime D.property) (unionTime E.property) (h.trans (dyadic R l)) := by
  exact sound D.property E.property ht rt hc hl dh dr (witness_carries p)
    (fun i hi => witness_carries (q i hi))

end SFTDimension.Compression
