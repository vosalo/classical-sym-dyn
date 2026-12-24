import CompressionWitness

/-!
# From triangle and basis-change laws to the signed character formula

In common target coordinates, transporting an inclusion along an
automorphism gives a square. The two vertical basis changes may have
nonzero costs. The square identity and the triangle identity suffice
to obtain a character additive on legal localized maps.
-/

namespace SFTDimension.Compression
open LatticePath

variable {X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
    {T : AddAut X} {U : AddAut Y} {D : Node T} {E : Node U}
    {f : X ≃+ Y} {v : AddAut Y} {s : Submonoid ℕ}

theorem transport_extend (ft : Function.Semiconj f T U) (s : Submonoid ℕ) (D : Node T) :
    transport ft (extend s D) = extend s (transport ft D) := by
  apply Subtype.ext
  exact (carries_iff_eq (carries_transport ft (extend s D))).mp
    ((carries_transport ft D).saturate s)

theorem transport_trans (ft : Function.Semiconj f T U) (vt : Commute v U)
    (ut : Function.Semiconj v U U) (D : Node T) :
    transport ut (transport ft D) = transport (inter_action ft vt) D :=
  Subtype.ext (AddSubgroup.map_map D.val _ _)

theorem semiconj_of_commute (vt : Commute v U) : Function.Semiconj v U U :=
  fun x => DFunLike.congr_fun vt.eq x

theorem transport_edge {F G : Node U} (ut : Function.Semiconj v U U) (e : (system U).Edge F G) :
    (system U).Edge (transport ut F) (transport ut G) := by
  constructor
  · exact AddSubgroup.map_mono (K := F.val) (K' := G.val) e.1
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨U x,e.2 (show U x ∈ (advance G).val from ⟨x,hx,rfl⟩),ut x⟩

noncomputable def movePath (ut : Function.Semiconj v U U) {F G : Node U} (p : Path (system U) F G) :
    Path (system U) (transport ut F) (transport ut G) := by
  induction p with
  | nil _ => exact .nil _
  | edge _ _ e => exact .edge _ _ (transport_edge ut e)
  | rev _ ih => exact ih.rev
  | comp _ _ ip iq => exact ip.comp iq

/-- Only per-edge and per-basis-change identities are required. No
composition law for the costs of arbitrary paths is assumed. -/
structure BasisCosts (D : Node T) (E : Node U) (A : Type*) [AddCommGroup A] where
  edge : LatticePath.Character (system U) A
  start : (X ≃+ Y) → A
  change : AddAut Y → Node U → A
  basis : ∀ {f : X ≃+ Y} {v : AddAut Y} (ft : Function.Semiconj f T U),
    Commute v U → start (f.trans v) = start f + change v (transport ft D)
  square : ∀ {v : AddAut Y} (ut : Function.Semiconj v U U) {F G : Node U},
    (system U).Edge F G →
    change v F + edge.value (transport ut F) (transport ut G) =
      edge.value F G + change v G

namespace BasisCosts

variable (b : BasisCosts D E A)

theorem move_sum (ut : Function.Semiconj v U U) {F G : Node U} (p : Path (system U) F G) :
    b.change v F + b.edge.sum (movePath ut p) = b.edge.sum p + b.change v G := by
  induction p with
  | nil => change _ + 0 = 0 + _; rw [add_zero,zero_add]
  | edge _ _ e => exact b.square ut e
  | rev p ih =>
    change _ + -b.edge.sum (movePath ut p) = -b.edge.sum p + _
    apply add_left_cancel (a := b.edge.sum p)
    rw [add_neg_cancel_left, ← add_assoc, ← ih, add_neg_cancel_right]
  | comp p q ip iq =>
    change _ + (b.edge.sum (movePath ut p) + b.edge.sum (movePath ut q)) =
      (b.edge.sum p + b.edge.sum q) + _
    rw [← add_assoc, ip, add_assoc, iq, add_assoc]

/-- Relation between a rational map and the sum of a legal path
representing it, including its initial basis change. -/
def Scores (f : X ≃+ Y) (a : A) :=
  ∃ (ft : Function.Semiconj f T U) (p : Path (system U) (transport ft D) E),
    b.start f + b.edge.sum p = a

def LoopScores (v : AddAut Y) (a : A) :=
  ∃ (ut : Function.Semiconj v U U) (p : Path (system U) (transport ut E) E),
    b.change v E + b.edge.sum p = a

theorem unique {a a' : A} (h : b.Scores f a) (k : b.Scores f a') : a = a' := by
  obtain ⟨ft,p,rfl⟩ := h
  obtain ⟨_,q,rfl⟩ := k
  rw [b.edge.path_independent p q]

theorem loop_unique {a a' : A} (h : b.LoopScores v a) (k : b.LoopScores v a') : a = a' := by
  obtain ⟨ut,p,rfl⟩ := h
  obtain ⟨_,q,rfl⟩ := k
  rw [b.edge.path_independent p q]

theorem compose {a a' : A} (h : b.Scores f a) (k : b.LoopScores v a') (vt : Commute v U) :
    b.Scores (f.trans v) (a+a') := by
  obtain ⟨ft,p,rfl⟩ := h
  obtain ⟨ut,q,rfl⟩ := k
  refine ⟨inter_action ft vt,?_⟩
  rw [← transport_trans ft vt ut]
  refine ⟨(movePath ut p).comp q,?_⟩
  rw [LatticePath.Character.sum,b.basis ft vt,add_assoc, ← add_assoc (b.change v _),
    b.move_sum,add_assoc,add_assoc]

noncomputable def read (P : A → Prop) : A := by
  classical
  exact if h : ∃ a, P a then Classical.choose h else 0

theorem read_spec {P : A → Prop} (h : ∃ a, P a) : P (read P) := by
  classical
  rw [read,dif_pos h]
  exact Classical.choose_spec h

theorem path_of_carries (hd : Generated D) (he : Generated E) (ft : Function.Semiconj f T U)
    (h : Carries (sat s (unionTime D.property)) (sat s (unionTime E.property)) f) :
    Nonempty (Path (system U) (transport ft (extend s D)) (extend s E)) := by
  rw [transport_extend]
  exact (witness_iff s hd he ft).mpr h

/-- Local additive character derived from the two basis-change laws
and the inclusion-triangle law. -/
noncomputable def character (hd : Generated D) (he : Generated E)
    (c : BasisCosts (extend s D) (extend s E) A) :
    Compression.Character (sat s (unionTime D.property)) (sat s (unionTime E.property)) T U A where
  value f := read (c.Scores f)
  loop u := read (c.LoopScores u)
  comp := by
    intro f v hf ft hv vt
    have ut := semiconj_of_commute vt
    obtain ⟨p⟩ := path_of_carries hd he ft hf
    obtain ⟨q⟩ := path_of_carries he he ut hv
    have a : ∃ a, c.Scores f a := ⟨_,ft,p,rfl⟩
    have b : ∃ a, c.LoopScores v a := ⟨_,ut,q,rfl⟩
    have r := c.compose (read_spec a) (read_spec b) vt
    exact c.unique (read_spec ⟨_,r⟩) r

theorem repeat_loop {a a' : A} (h : b.Scores f a) (k : b.LoopScores v a') (n : ℕ) :
    b.Scores (f.trans (v^n : AddAut Y)) (a+n • a') := by
  induction n with
  | zero => rw [pow_zero, zero_smul, add_zero]; exact h
  | succ n ih =>
    have vt : Commute v U := by
      obtain ⟨ut,_,_⟩ := k
      exact AddEquiv.ext (fun x => ut x)
    rw [pow_succ',succ_nsmul,← add_assoc]
    exact b.compose (f := f.trans (v^n : AddAut Y)) ih k vt

theorem word {a : A} {w : ℕ → A} {S : ℕ → AddAut Y} {l : ℕ}
    (h : b.Scores f a) (k : ∀ i < l, b.LoopScores (S i) (w i)) :
    b.Scores (f.trans (dyadic S l)) (a + ∑ i ∈ Finset.range l, (2 ^ i : ℕ) • w i) := by
  induction l with
  | zero => rw [dyadic,Finset.range_zero,Finset.sum_empty,add_zero]; exact h
  | succ i ih =>
    rw [dyadic,Finset.sum_range_succ,← add_assoc]
    exact b.repeat_loop (ih (fun j hj => k j (Nat.lt_succ_of_lt hj))) (k i (Nat.lt_succ_self _)) _

/-- This version constructs the signed sum as a relation witnessed by
an actual path. It also works without finite generation. -/
theorem compressed_score {a : A} {w : ℕ → A} {R Γ : ℕ → AddAut Y} {l : ℕ}
    (hc : Compatible R Γ l) (hl : Γ l = 1)
    (h : b.Scores (f.trans (Γ 0)) a) (k : ∀ i < l, b.LoopScores (step R Γ i) (w i)) :
    b.Scores (f.trans (dyadic R l)) (a + ∑ i ∈ Finset.range l, (2 ^ i : ℕ) • w i) := by
  rw [← same_map f hc hl]
  exact b.word h k

end BasisCosts

end SFTDimension.Compression
