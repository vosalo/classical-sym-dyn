import CompressionPathValue
import CompressionDiagonal

/-!
# Soundness of compressed integral path certificates

The target is the original pair of time-stable subgroups. The input
contains one localized path and a list of localized loops, described by
their signed sums, plus ordinary denominator bounds on the written
factors. The output supplies integral transport and an integral path of
the claimed signed sum. No basis-change or path law on compressed maps
is postulated. The edge and basis-change laws and their compatibility
with scalar extension are explicit hypotheses.
-/

namespace SFTDimension.Compression
open LatticePath

variable {X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
    {T : AddAut X} {U : AddAut Y} {D : Node T} {E : Node U}
    {f : X ≃+ Y} {s : Submonoid ℕ}

theorem extend_edge (s : Submonoid ℕ) {F G : Node U} (e : (system U).Edge F G) :
    (system U).Edge (extend s F) (extend s G) := by
  constructor
  · rintro x ⟨d,hd,hx⟩
    exact ⟨d,hd,e.1 hx⟩
  · rintro _ ⟨x,⟨d,hd,hx⟩,rfl⟩
    refine ⟨d,hd,?_⟩
    change d • U x ∈ F.val
    rw [← map_nsmul]
    exact e.2 (show U (d • x) ∈ (advance G).val from ⟨d • x,hx,rfl⟩)

/-- The path with the same signed sum after scalar extension. -/
theorem extend_path
    {c b : LatticePath.Character (system U) A}
    (match_edge : ∀ F G, (system U).Edge F G → c.value F G = b.value (extend s F) (extend s G))
    {F G : Node U} (p : Path (system U) F G) :
    ∃ q : Path (system U) (extend s F) (extend s G), b.sum q = c.sum p := by
  induction p with
  | nil _ => exact ⟨.nil _,rfl⟩
  | edge _ _ e => exact ⟨.edge _ _ (extend_edge s e),(match_edge _ _ e).symm⟩
  | rev _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q.rev,congrArg Neg.neg hq⟩
  | comp _ _ ip iq =>
    obtain ⟨p,hp⟩ := ip
    obtain ⟨q,hq⟩ := iq
    exact ⟨p.comp q,congrArg₂ (· + ·) hp hq⟩

theorem sat_bot (M : AddSubgroup X) : sat ⊥ M = M := by
  refine le_antisymm ?_ (le_sat _ _)
  rintro x ⟨d,hd,hx⟩
  change d = 1 at hd
  rwa [hd,one_smul] at hx

theorem extend_bot (F : Node U) : extend ⊥ F = F := Subtype.ext (sat_bot _)

theorem ordinary_path (hd : Generated D) (he : Generated E) (ft : Function.Semiconj f T U)
    (h : Carries (unionTime D.property) (unionTime E.property) f) :
    Nonempty (Path (system U) (transport ft D) E) := by
  have p := (witness_iff ⊥ hd he ft).mpr (h.saturate ⊥)
  unfold Witness at p
  rwa [extend_bot,extend_bot] at p

namespace BasisCosts

variable {c : BasisCosts D E A} {b : BasisCosts (extend s D) (extend s E) A}

/-- A localized path implies both semiconjugacy and equality of the
localized direct-limit groups under the indicated rational map. -/
theorem local_action {a : A} (h : b.Scores f a) :
    Function.Semiconj f T U ∧
    Carries (sat s (unionTime D.property)) (sat s (unionTime E.property)) f := by
  obtain ⟨ft,p,_⟩ := h
  rw [transport_extend] at p
  exact ⟨ft,witness_carries p⟩

theorem score_transfer
    (start : c.start f = b.start f)
    (match_edge : ∀ F G, (system U).Edge F G →
      c.edge.value F G = b.edge.value (extend s F) (extend s G))
    {a : A} (h : c.Scores f a) : b.Scores f a := by
  obtain ⟨ft,p,rfl⟩ := h
  obtain ⟨q,hq⟩ := extend_path match_edge p
  refine ⟨ft,?_⟩
  rw [transport_extend]
  exact ⟨q,by rw [hq,start]⟩

theorem descend {a : A} (hd : Generated D) (he : Generated E)
    (start : c.start f = b.start f)
    (match_edge : ∀ F G, (system U).Edge F G →
      c.edge.value F G = b.edge.value (extend s F) (extend s G))
    (h : b.Scores f a) (act : Carries (unionTime D.property) (unionTime E.property) f) :
    c.Scores f a := by
  obtain ⟨ft,_⟩ := local_action h
  obtain ⟨p⟩ := ordinary_path hd he ft act
  have v : c.Scores f (c.start f + c.edge.sum p) := ⟨ft,p,rfl⟩
  exact (b.unique (score_transfer start match_edge v) h) ▸ v

end BasisCosts

/-- Soundness with signed values. Only the original h and R have to
clear their denominators using B. Finite generation is needed to obtain
the integral path. The local path inputs are existential statements
whose witnesses include the actual signed inclusion zigzags. -/
theorem signed_sound {B l : ℕ} {R Γ : ℕ → AddAut Y} {h : X ≃+ Y}
    {a : A} {w : ℕ → A}
    (hd : Generated D) (he : Generated E)
    (hc : Compatible R Γ l) (hl : Γ l = 1)
    (dh : Clears B D.val E.val h) (dr : ∀ i < l, Clears B E.val E.val (R i))
    (c : BasisCosts D E A)
    (b : BasisCosts (extend (primeTo B) D) (extend (primeTo B) E) A)
    (start : c.start (h.trans (dyadic R l)) = b.start (h.trans (dyadic R l)))
    (match_edge : ∀ F G, (system U).Edge F G →
      c.edge.value F G = b.edge.value (extend (primeTo B) F) (extend (primeTo B) G))
    (p : b.Scores (h.trans (Γ 0)) a)
    (q : ∀ i < l, b.LoopScores (step R Γ i) (w i)) :
    Function.Semiconj (h.trans (dyadic R l)) T U ∧
    Carries (unionTime D.property) (unionTime E.property) (h.trans (dyadic R l)) ∧
    c.Scores (h.trans (dyadic R l)) (a + ∑ i ∈ Finset.range l, (2 ^ i : ℕ) • w i) := by
  have loc := b.compressed_score hc hl p q
  obtain ⟨ft,act⟩ := BasisCosts.local_action loc
  have ordinary := dh.away.trans (Carries.word (l := l) (R := R) (fun i hi => (dr i hi).away))
  have inv : Carries (away B (unionTime D.property)) (away B (unionTime E.property))
      (h.trans (dyadic R l)) := by
    unfold away
    rw [sat_unionTime,sat_unionTime]
    exact ordinary.limits _ _ ft
  have global := Carries.patch act inv
  exact ⟨ft,global,BasisCosts.descend hd he start match_edge loc global⟩

end SFTDimension.Compression
