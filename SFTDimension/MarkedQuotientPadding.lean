import SFTDimension.MarkedAcceptedWitness
import SFTDimension.WeightedTableDet

/-! Exact inert padding of specified free lifts and quotient
maps. No equality up to relation, no choice of a second high witness. -/
namespace SFTDimension.MarkedQuotientPadding
open Whitehead PresentationModel Stream StreamBalancedEndpoint FreePolynomialMatrix Precision Interpolate
open Lean.Grind AddCommMonoid AddCommGroup Semiring Std AnalyticMatrix
open SeriesInverse SeriesDeterminant ActiveBoard
open WeightedPresentation
noncomputable section
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

abbrev Free (d : Nat) := Stream.M d
variable {a b c : Nat} {W X Y : Space}

def Carries {F G : Space} (p : Hom F W) (q : Hom G X)
    (u : Hom W X) (L : Hom F G) : Prop :=
  ∀ x, q (L x)=u (p x)

theorem Carries.comp {F G H : Space} {p : Hom F W} {q : Hom G X}
    {r : Hom H Y} {u : Hom W X} {v : Hom X Y}
    {L : Hom F G} {R : Hom G H}
    (h : Carries p q u L) (k : Carries q r v R) :
    Carries p r (v.comp u) (R.comp L) := by
  intro x; exact (k (L x)).trans (congrArg v (h x))

theorem Carries.inv {F : Space} {p : Hom F W} {q : Hom F X}
    {u : Hom W X} {v : Hom X W}
    (L : Auto F) (left : ∀ x,v (u x)=x) (h : Carries p q u L.f) :
    Carries q p v L.g := by
  intro x
  have e := h (L.g x)
  rw [L.right] at e
  rw [e,left]

theorem Carries.unique {F G : Space} {p : Hom F W} {q : Hom G X}
    {u v : Hom W X} {L : Hom F G} (onto : Function.Surjective p)
    (h : Carries p q u L) (k : Carries p q v L) : u=v := by
  apply Comparison.hom_ext
  intro y; obtain ⟨x,rfl⟩:=onto y
  exact (h x).symm.trans (k x)

/-- Every coordinate embedding has a literal polynomial-coordinate
projection. The discarded coordinates will be identity relations. -/
def project (f : Fin a → Fin b) : Hom (Free b) (Free a) where
  fn x := ⟨fun n i=>x.atN n (f i),by
    obtain ⟨N,hN⟩:=x.law
    exact ⟨N,fun n h=>funext (fun i=>congrFun (hN n h) (f i))⟩⟩
  add _ _ := by apply PresentationModel.ext; intro n; rfl
  time _ := by apply PresentationModel.ext; intro n; cases n <;> rfl

def putAt (f : Fin a→Fin b) (x : Free a) (n : Nat) (i : Fin b) : Int :=
  if h : ∃ j,f j=i then x.atN n (Classical.choose h) else 0

def insert (f : Fin a → Fin b) : Hom (Free a) (Free b) where
  fn x := ⟨putAt f x,by
    obtain ⟨N,hN⟩:=x.law
    refine ⟨N,fun n hn=>?_⟩
    funext i; unfold putAt; split
    · exact congrFun (hN n hn) _
    · rfl⟩
  add x y := by
    apply PresentationModel.ext
    intro n; funext i
    change putAt f (x+y) n i=putAt f x n i+putAt f y n i
    unfold putAt;split <;> rfl
  time x := by
    apply PresentationModel.ext
    intro n; funext i
    cases n with
    | zero => change putAt f ((Free a).t x) 0 i=0
              unfold putAt;split <;> rfl
    | succ n => change putAt f ((Free a).t x) (n+1) i=putAt f x n i
                unfold putAt;split <;> rfl

theorem insert_inside (f : Fin a→Fin b) (inj : Function.Injective f)
    (x : Free a) (n : Nat) (i : Fin a) :
    (insert f x).atN n (f i)=x.atN n i := by
  have t : ∃ j,f j=f i := ⟨i,rfl⟩
  change putAt f x n (f i)=_
  rw [putAt,dif_pos t,inj (Classical.choose_spec t)]

theorem insert_outside (f : Fin a→Fin b) (x : Free a) (n : Nat)
    (i : Fin b) (out : ¬∃ j,f j=i) :
    (insert f x).atN n i=0 := by
  change putAt f x n i=0; rw [putAt,dif_neg out]

theorem project_insert (f : Fin a→Fin b) (inj : Function.Injective f) (x : Free a) :
    project f (insert f x)=x := by
  apply PresentationModel.ext
  intro n; funext i
  exact insert_inside f inj x n i

theorem project_onto (f : Fin a→Fin b) (inj : Function.Injective f) :
    Function.Surjective (project f) := fun x=>⟨insert f x,project_insert f inj x⟩

theorem project_gen_inside (f : Fin a→Fin b) (inj : Function.Injective f) (i : Fin a) :
    project f (gen (f i))=gen i := by
  apply PresentationModel.ext
  intro n; funext j
  change (gen (f i)).atN n (f j)=(gen i).atN n j
  simp only [gen_coeff,inj.eq_iff]

theorem project_gen_outside (f : Fin a→Fin b) (i : Fin b)
    (out : ¬∃ j,f j=i) : project f (gen i)=0 := by
  apply PresentationModel.ext
  intro n; funext j
  change (gen i).atN n (f j)=0
  rw [gen_coeff,if_neg (fun e=>out ⟨j,e⟩)]
  split <;> rfl

/-- Extend L by identity on unused coordinates, retaining the very same L
on the board f. This definition works for nonconsecutive f as well. -/
def padHom (f : Fin a→Fin b) (L : Hom (Free a) (Free a)) :
    Hom (Free b) (Free b) :=
  extendBasis (basis (Z b)) (fun j=>
    if h : ∃ i,f i=j then insert f (L (gen (Classical.choose h))) else gen j)

theorem padHom_gen_inside (f : Fin a→Fin b) (inj : Function.Injective f)
    (L : Hom (Free a) (Free a)) (j : Fin a) :
    padHom f L (gen (f j))=insert f (L (gen j)) := by
  have h : ∃ i,f i=f j := ⟨j,rfl⟩
  unfold padHom
  refine (extendBasis_gen (basis (Z b)) _ (f j)).trans ?_
  rw [dif_pos h,inj (Classical.choose_spec h)]

theorem padHom_gen_outside (f : Fin a→Fin b) (L : Hom (Free a) (Free a))
    (j : Fin b) (out : ¬∃ i,f i=j) :
    padHom f L (gen j)=gen j := by
  unfold padHom
  refine (extendBasis_gen (basis (Z b)) _ j).trans ?_
  rw [dif_neg out]

theorem project_pad (f : Fin a→Fin b) (inj : Function.Injective f)
    (L : Hom (Free a) (Free a)) :
    (project f).comp (padHom f L)=L.comp (project f) := by
  apply (basis (Z b)).unique
  intro j
  change project f (padHom f L (gen j))=L (project f (gen j))
  by_cases on : ∃ i,f i=j
  · obtain ⟨i,rfl⟩:=on
    rw [padHom_gen_inside f inj,project_gen_inside f inj,project_insert f inj]
  · rw [padHom_gen_outside f L j on,project_gen_outside f j on,L.zero]

theorem pad_carries (f : Fin a→Fin b) (inj : Function.Injective f)
    {p : Hom (Free a) W} {q : Hom (Free a) X} {u : Hom W X}
    {L : Hom (Free a) (Free a)} (h : Carries p q u L) :
    Carries (p.comp (project f)) (q.comp (project f)) u (padHom f L) := by
  intro x
  simp only [Hom.comp_fn]
  have e:=congrArg (fun h : Hom (Free b) (Free a)=>h x) (project_pad f inj L)
  simp only [Hom.comp_fn] at e
  rw [e,h]

theorem read_pad (f : Fin a→Fin b) (inj : Function.Injective f)
    (L : Hom (Free a) (Free a)) :
    read (padHom f L)=ActiveBoard.pad f (read L) := by
  funext i j n
  by_cases h : ∃ k,f k=j
  · obtain ⟨j,rfl⟩:=h
    change (padHom f L (gen (f j))).atN n i=_
    rw [padHom_gen_inside f inj]
    by_cases q : ∃ k,f k=i
    · obtain ⟨i,rfl⟩:=q
      rw [insert_inside f inj,ActiveBoard.pad_inside f inj]
      rfl
    · rw [insert_outside _ _ _ _ q,ActiveBoard.pad_outside _ _ _ _ (.inl q)]
      have ne : i≠f j := fun z=>q ⟨j,z.symm⟩
      simp [AnalyticMatrix.I,SeriesDeterminant.identity,ne]
  · change (padHom f L (gen j)).atN n i=_
    rw [padHom_gen_outside _ _ _ h,gen_coeff,ActiveBoard.pad_outside _ _ _ _ (.inr h)]
    by_cases he : i=j <;> by_cases hn : n=0 <;>
      simp [he,hn,AnalyticMatrix.I,SeriesDeterminant.identity,SeriesInverse.unit]

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem readK_pad (f : Fin a→Fin b) (inj : Function.Injective f)
    (L : Hom (Free a) (Free a)) :
    readK (K:=K) (padHom f L)=ActiveBoard.pad f (readK (K:=K) L) := by
  unfold readK
  rw [read_pad f inj,ActiveBoard.cast_pad f inj]

theorem free_eq_of_readK {L R : Hom (Free b) (Free b)}
    (e : readK (K:=K) L=readK (K:=K) R) : L=R :=
  read_inj (HubChart.castMatrix_injective_field e)

/-- Restrict an equality of specified lifts, not of endpoint matrices.
No square proof is needed on sterile coordinates except their image zero. -/
theorem carries_of_padding {p : Hom (Free a) W} {q : Hom (Free a) X}
    (f : Fin a→Fin b) (inj : Function.Injective f)
    {u : Hom W X} {L : Hom (Free a) (Free a)} {M : Hom (Free b) (Free b)}
    (eq : readK (K:=K) M=ActiveBoard.pad f (readK (K:=K) L))
    (h : Carries p q u L) :
    Carries (p.comp (project f)) (q.comp (project f)) u M := by
  have e : M=padHom f L := free_eq_of_readK (eq.trans (readK_pad f inj L).symm)
  rw [e]; exact pad_carries f inj h

theorem project_comp (f : Fin a→Fin b) (g : Fin b→Fin c) :
    (project f).comp (project g)=project (g ∘ f) := by
  apply Comparison.hom_ext
  intro x; apply PresentationModel.ext; intro n; rfl

theorem packedPi (P : Presentation (Free a) W) :
    (packedPres (d:=a) (e:=a) P.stable).π=
      P.π.comp (project (Fin.castAdd a)) := by
  apply Comparison.hom_ext
  intro x
  change P.π (unpackPair a a x).1=P.π (project (Fin.castAdd a) x)
  rfl

theorem append_carries {p : Hom (Free a) W} {q : Hom (Free a) X}
    {u : Hom W X} {L : Hom (Free a) (Free a)} {M : Hom (Free (a+1)) (Free (a+1))}
    (eq : readK (K:=K) M=AnalyticStableTrack.appendSlot (readK (K:=K) L))
    (h : Carries p q u L) :
    Carries (p.comp (project Fin.castSucc)) (q.comp (project Fin.castSucc)) u M := by
  rw [PackedIdentityShape.append_pad] at eq
  exact carries_of_padding (Fin.castSucc : Fin a → Fin (a+1)) (fun i j e=>Fin.ext (congrArg (@Fin.val (a+1)) e)) eq h

/-- The balanced block retained by the accepted certificate really
carries the specified comparison on the weighted quotient. -/
theorem balanced_carries {P : Presentation (Free a) W}
    {Q : Presentation (Free a) X} {u : Hom W X} {h : Nat}
    (b : CrossPresentationDefect.Comparison P Q u h) :
    Carries (packedPres (d:=a) (e:=a) P.stable).π
      (packedPres (d:=a) (e:=a) Q.stable).π u
      (packedAuto (pair b.L b.R.inv)).f :=
  packed_quotient b.exact_balanced.1

#print axioms append_carries
#print axioms balanced_carries
#print axioms read_pad
#print axioms carries_of_padding
end
end SFTDimension.MarkedQuotientPadding
