import SFTDimension.SignedScreen
/-!
A single coset from a base equivalence and relative generators.
The rows are computed from pairs of nonnegative matrices and delays.
Their soundness is unconditional. To get completeness it suffices to
supply one least positive residue at each missing period, subject to
vanishing at the earlier gaps. This does not decide when such a
residue exists or certify its minimality.
-/
namespace SFTDimension.Signed.Effective
open FiniteImage OrbitCount
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

structure Data (X : Mat d d) (Y : Mat e e) where
  P : Mat d e
  Q : Mat e d
  k : Nat
  l : Nat
  h : SE X Y P Q (k+l)

namespace Data

def iso (t : Data X Y) : Iso X Y := t.h.iso

theorem covers (U : Iso X Y) : ∃ t : Data X Y, t.iso.act = U.act := by
  obtain ⟨P,Q,k,l,h,g⟩ := present U
  exact ⟨⟨P,Q,k,l,h⟩,g.symm⟩

def row (t : Data X Y) : Row := (representative t.h).row (counts X).length

theorem read (t : Data X Y) {i : Nat} (hi : 2 ≤ i) (lo : i < (counts X).length) :
    Decision.Table.digit t.row i = chi t.iso i := by
  rw [row,Walk.row_spec _ hi lo]
  exact computed t.h (by omega)

def coset (t : Data X Y) (gs : List (Data X X)) : Coset :=
  ⟨t.row,gs.map row⟩

variable (t : Data X Y) (gs : List (Data X X))

theorem fetch (a : Coset.Letter) (h : a ∈ (t.coset gs).alphabet) :
    ∃ z ∈ gs, (t.coset gs).vector a = z.row := by
  have ha := ((t.coset gs).mem_alphabet a).mp h
  simp only [coset,List.length_map] at ha
  exact ⟨gs[a.1],List.getElem_mem _,by simp [Coset.vector,coset,ha]⟩

theorem inverse (U : Iso X X) (i : Nat) (hi : 2 ≤ i) :
    chi U.flip i = (i - chi U i) % i := by
  have e : (remove (Iso.ident X) U).act = U.flip.act := rfl
  rw [← chi_ext _ _ e (by omega),chi_sub _ _ (by omega),chi_identity _ (by omega),Nat.zero_add]

def Gap (X : Mat d d) (i : Nat) :=
  2 ≤ i ∧ i < (counts X).length ∧ count X i = 0

theorem letter (a : Coset.Letter) (h : a ∈ (t.coset gs).alphabet) :
    ∃ U : Iso X X, ∀ i, Gap X i →
      signed i a.2 (Decision.Table.digit ((t.coset gs).vector a) i) % i = chi U i := by
  obtain ⟨z,_,he⟩ := t.fetch gs a h
  refine ⟨if a.2 then z.iso.flip else z.iso,fun i g => ?_⟩
  have sm := chi_bound z.iso (n:=i) (by have := g.1; omega)
  rw [he,z.read g.1 g.2.1,signed]
  split
  · rw [Nat.mod_eq_of_lt sm,inverse _ _ g.1]
  · exact Nat.mod_eq_of_lt sm

theorem real (w : List Coset.Letter) (hw : w ⊆ (t.coset gs).alphabet) :
    ∃ U : Iso X Y, Agrees (counts X) (count X) (t.coset gs) w (chi U) := by
  induction w with
  | nil =>
    refine ⟨t.iso,fun i hi lo _ => ?_⟩
    change Decision.Table.digit t.row i % i = _
    rw [t.read hi lo,Nat.mod_eq_of_lt (chi_bound _ (by omega))]
  | cons a w ih =>
    obtain ⟨U,hu⟩ := ih (fun _ hm => hw (List.mem_cons_of_mem _ hm))
    obtain ⟨V,hv⟩ := t.letter gs a (hw (List.mem_cons_self ..))
    refine ⟨V.thenIso U,fun i hi lo z => ?_⟩
    rw [Coset.total,chi_comp _ _ (by omega),Nat.add_mod,hu i hi lo z,hv i ⟨hi,lo,z⟩,Nat.add_comm]

def Earlier (i : Nat) (U : Iso X X) : Prop :=
  ∀ j, Gap X j → j < i → chi U j = 0

def Leads (i : Nat) (V : Iso X X) :=
  Earlier i V ∧ 0 < chi V i ∧
  ∀ U : Iso X X, Earlier i U → 0 < chi U i → chi V i ≤ chi U i

def Enough (gs : List (Data X X)) : Prop :=
  ∀ i, Gap X i → (∃ U : Iso X X, Earlier i U ∧ 0 < chi U i) →
    ∃ z ∈ gs, Leads i z.iso

def Spanned (U : Iso X X) : Prop :=
  ∃ w, w ⊆ (t.coset gs).alphabet ∧
    Agrees (counts X) (count X) (t.coset gs) w (chi (U.thenIso t.iso))

theorem zero (U : Iso X X) (h : ∀ i, Gap X i → chi U i = 0) : Spanned t gs U := by
  refine ⟨[],by simp,fun i hi lo z => ?_⟩
  change Decision.Table.digit t.row i % i = _
  rw [t.read hi lo,chi_comp _ _ (by omega),h i ⟨hi,lo,z⟩,Nat.zero_add]

theorem restore (U : Iso X X) (z : Data X X) (hz : z ∈ gs)
    (p : Spanned t gs (remove U z.iso)) : Spanned t gs U := by
  obtain ⟨w,hw,g⟩ := p
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
  let a : Coset.Letter := (j,false)
  have mem : a ∈ (t.coset gs).alphabet :=
    ((t.coset gs).mem_alphabet a).mpr (by simpa [coset,a])
  have vec : (t.coset gs).vector a = gs[j].row := by simp [Coset.vector,coset,a,hj]
  refine ⟨a::w,List.cons_subset.mpr ⟨mem,hw⟩,fun i hi lo h => ?_⟩
  let V := gs[j].iso
  have act : ((remove U V).thenIso V).act = U.act := funext (fun x => V.right (U.act x))
  rw [Coset.total,vec,read _ hi lo]
  change ((t.coset gs).total i w + chi V i) % i = _
  have f := chi_ext _ U act (n:=i) (by omega)
  rw [chi_comp _ _ (by omega)] at f
  rw [← Nat.mod_add_mod,g i hi lo h,chi_comp _ _ (by omega),chi_comp U _ (by omega),← f,
      Nat.mod_add_mod,Nat.mod_add_mod]
  rw [Nat.add_assoc,Nat.add_comm (chi t.iso i),← Nat.add_assoc]

theorem span (en : Enough gs) (i : Nat) (U : Iso X X) (p : Earlier i U) :
    Spanned t gs U := by
  by_cases lo : i < (counts X).length
  · by_cases c : Gap X i ∧ 0 < chi U i
    · obtain ⟨z,hz,b,v,h⟩ := en i c.1 ⟨U,p,c.2⟩
      have low := h U p c.2
      have u : Earlier i (remove U z.iso) := by
        intro j g lt
        rw [chi_sub _ _ (by have := g.1; omega),p j g lt,b j g lt,Nat.zero_add,
          Nat.sub_zero,Nat.mod_self]
      have smaller : chi (remove U z.iso) i < chi U i := by
        rw [chi_sub _ _ (by have := c.1.1; omega),
          show chi U i + i - chi z.iso i = chi U i - chi z.iso i + i by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by
            have := chi_bound U (n:=i) (by have := c.1.1; omega)
            omega)]
        omega
      exact t.restore gs U z hz (span en i _ u)
    · have step : Earlier (i+1) U := by
        intro j g lt
        by_cases ij : j = i
        · subst j
          exact Nat.eq_zero_of_not_pos (fun h => c ⟨g,h⟩)
        · exact p j g (by omega)
      exact span en (i+1) _ step
  · exact t.zero gs U (fun j h => p j h (by have := h.2.1; omega))
termination_by ((counts X).length - i, chi U i)
decreasing_by all_goals first | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.left; omega)

theorem arithmetic (en : Enough gs) :
    Unmarked.Arithmetic (chi (A:=X) (B:=Y)) [t.coset gs] := by
  constructor
  · intro C h w hw
    obtain rfl := List.mem_singleton.mp h
    exact t.real gs w hw
  · intro U
    let V := U.thenIso t.iso.flip
    have act : (V.thenIso t.iso).act = U.act := funext fun x => t.iso.right _
    obtain ⟨w,hw,h⟩ := t.span gs en 0 V (fun _ _ lt => (Nat.not_lt_zero _ lt).elim)
    refine ⟨_,List.mem_singleton_self _,w,hw,fun i hi lo z => ?_⟩
    exact (h i hi lo z).trans (chi_ext _ _ act (by omega))

def evaluate := Unmarked.test X Y [t.coset gs]

theorem reject (x : Primitive X) (y : Primitive Y) (en : Enough gs)
    (no : t.evaluate gs = false) : ¬ Topology.Conjugate X Y :=
  rejected_character x y (t.arithmetic gs en) no

theorem correct (x : Primitive X) (y : Primitive Y) (en : Enough gs) (pos : Descent X Y) :
    t.evaluate gs = true ↔ Topology.Conjugate X Y :=
  Signed.correct x y (image_iff_arithmetic.mpr (t.arithmetic gs en)) pos

private theorem minimize (F : Nat → Prop) (n : Nat) (h : F n) :
    ∃ k, F k ∧ ∀ j, F j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : ∃ j, j < n ∧ F j
    · obtain ⟨j,hj,b⟩ := sm
      exact ih j hj b
    · exact ⟨n,h,fun j g => Nat.le_of_not_gt (fun lt => sm ⟨j,lt,g⟩)⟩

theorem minimum {i : Nat} (g : Gap X i)
    (existsPositive : ∃ U : Iso X X, Earlier i U ∧ 0 < chi U i) :
    ∃ z : Data X X, Leads i z.iso := by
  let F := fun n => ∃ U : Iso X X, Earlier i U ∧ 0 < chi U i ∧ chi U i = n
  obtain ⟨U,p,h⟩ := existsPositive
  obtain ⟨_,⟨V,a,b,rfl⟩,le⟩ := minimize F _ ⟨U,p,h,rfl⟩
  obtain ⟨z,H⟩ := covers V
  have eq := chi_ext _ _ H (n:=i) (by have := g.1; omega)
  refine ⟨z,?_,by omega,fun W p' h' => ?_⟩
  · intro j u lt
    rw [chi_ext _ _ H (by have := u.1; omega)]
    exact a j u lt
  · rw [eq]
    exact le _ ⟨W,p',h',rfl⟩

private theorem forList (l : List Nat) (X : Mat d d) :
    ∃ zs : List (Data X X), zs.length ≤ l.length ∧
      ∀ i ∈ l, Gap X i → (∃ U : Iso X X, Earlier i U ∧ 0 < chi U i) →
        ∃ z ∈ zs, Leads i z.iso := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons i l ih =>
    obtain ⟨zs,le,h⟩ := ih
    by_cases yes : ∃ z : Data X X, Leads i z.iso
    · obtain ⟨z,p⟩ := yes
      refine ⟨z::zs,by simp [le],?_⟩
      intro j hj g e
      rcases List.mem_cons.mp hj with rfl|u
      · exact ⟨z,List.mem_cons_self ..,p⟩
      · obtain ⟨w,hw,q⟩ := h j u g e
        exact ⟨w,List.mem_cons_of_mem _ hw,q⟩
    · refine ⟨zs,by simp; omega,?_⟩
      intro j hj g e
      rcases List.mem_cons.mp hj with rfl|u
      · exact (yes (minimum g e)).elim
      · exact h j u g e

def gaps (X : Mat d d) :=
  (List.range (counts X).length).filter fun i => decide (2 ≤ i ∧ count X i = 0)

/-- Existence only. The number of generators is bounded independently
of the rank of the group of automorphisms of the dimension triple. -/
theorem enough_exists (X : Mat d d) :
    ∃ zs : List (Data X X), zs.length ≤ (gaps X).length ∧ Enough zs := by
  obtain ⟨zs,le,h⟩ := forList (gaps X) X
  refine ⟨zs,le,fun i g e => h i ?_ g e⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr g.2.1, decide_eq_true ⟨g.1,g.2.2⟩⟩

theorem unit_leaders (h : ∀ i, Gap X i → ∃ z ∈ gs, Earlier i z.iso ∧ chi z.iso i = 1) :
    Enough gs := by
  intro i g _
  obtain ⟨z,hz,p,c⟩ := h i g
  exact ⟨z,hz,p,by omega,fun _ _ _ => by omega⟩

end Data
end SFTDimension.Signed.Effective
