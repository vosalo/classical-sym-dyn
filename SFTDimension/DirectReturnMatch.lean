import SFTDimension.ReturnCorrespondence

/-!
Existence and uniqueness of a time-one matching on the short hub
periodic subsystem, from independent based-return bijections.
Both endpoint preparations are auxiliary drains, not positive
comparisons between the two shifts.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open HubPaddingSupply.ReturnPrefix Periodic RenewalCountdown
noncomputable section

variable {d b : Nat} {C D : Counts d}
variable (goodC : Good C) (goodD : Good D) (o : Fin d) (b : Nat)
variable (s : ∀j : Fin (b+1),Bijection (Fin (counts C o b j)) (Fin (counts D o b j)))

def reletter (a : RenewalCountdown.Name (counts C o b)) : RenewalCountdown.Name (counts D o b) :=
  ⟨a.1,(s a.1).act a.2⟩

theorem reletter_inj : Function.Injective (reletter o b s) := by
  intro a c h
  rcases a with ⟨i,k⟩
  rcases c with ⟨j,l⟩
  have e : i=j := congrArg Sigma.fst h
  subst j
  have z : (s i).act k=(s i).act l := by
    exact eq_of_heq (Sigma.mk.inj h).2
  have e := congrArg (s i).inv z
  rw [(s i).left,(s i).left] at e
  subst l
  rfl

theorem reletter_back (a : RenewalCountdown.Name (counts C o b)) :
    reletter o b (fun j=>(s j).flip) (reletter o b s a)=a := by
  rcases a with ⟨j,k⟩
  change (⟨j,(s j).inv ((s j).act k)⟩:RenewalCountdown.Name _)=⟨j,k⟩
  rw [(s j).left]

def relabelWords (X : Words C) : Words D :=
  fun i z=>∃ a : RenewalCountdown.Name (counts C o b),X i (actual goodC o b a) ∧ actual goodD o b (reletter o b s a)=z

theorem relabelWords_start (X : Words C) (i : Int) (a : RenewalCountdown.Name (counts C o b)) :
    relabelWords goodC goodD o b s X i (actual goodD o b (reletter o b s a))↔X i (actual goodC o b a) := by
  constructor
  · rintro ⟨c,h,e⟩
    rwa [reletter_inj o b s (actual_inj goodD o b e)] at h
  · intro h; exact ⟨a,h,rfl⟩

theorem relabelWords_shift (X : Words C) (t : Int) :
    relabelWords goodC goodD o b s (shift X t)=shift (relabelWords goodC goodD o b s X) t := rfl

theorem relabelWords_tiled {X : Words C} (tx : Tiled (lab C) X) (dir : Direct o X)
    (bound : ∀i x,X i x→x.edge.extra≤b) : Tiled (lab D) (relabelWords goodC goodD o b s X) where
  cover t := by
    obtain ⟨i,x,h,l,u⟩:=tx.cover t
    obtain ⟨a,rfl⟩:=actual_image goodC o b (dir i x h).1 (dir i x h).2 (bound i x h)
    exact ⟨i,actual goodD o b (reletter o b s a),⟨a,h,rfl⟩,l,u⟩
  sep := by
    rintro i x j y ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩
    rcases tx.sep ha hc with ⟨e,z⟩|u|u
    · exact .inl ⟨e,congrArg (fun a=>actual goodD o b (reletter o b s a)) (actual_inj goodC o b z)⟩
    · exact .inr (.inl u)
    · exact .inr (.inr u)
  join := by rintro i x j y ⟨a,ha,rfl⟩ ⟨c,hc,rfl⟩ _; rfl

theorem relabelWords_visits {X : Words C} (dir : Direct o X)
    (bound : ∀i x,X i x→x.edge.extra≤b) (i : Int) :
    Visit o (relabelWords goodC goodD o b s X) i↔Visit o X i := by
  constructor
  · rintro ⟨z,⟨a,ha,_⟩,_⟩
    exact ⟨actual goodC o b a,ha,rfl⟩
  · rintro ⟨x,h,sx⟩
    obtain ⟨a,rfl⟩:=actual_image goodC o b sx (dir i x h).2 (bound i x h)
    exact ⟨_,⟨a,h,rfl⟩,rfl⟩

theorem relabelWords_back {X : Words C} (dir : Direct o X)
    (bound : ∀i x,X i x→x.edge.extra≤b) :
    relabelWords goodD goodC o b (fun j=>(s j).flip) (relabelWords goodC goodD o b s X)=X := by
  funext i z; apply propext
  constructor
  · rintro ⟨c,⟨a,ha,l⟩,rfl⟩
    have eq := actual_inj goodD o b l
    rw [←eq,reletter_back]
    exact ha
  · intro h
    obtain ⟨a,rfl⟩:=actual_image goodC o b (dir i z h).1 (dir i z h).2 (bound i z h)
    exact ⟨reletter o b s a,⟨a,h,rfl⟩,by rw [reletter_back]⟩

theorem relabelWords_period {X : Words C} (dir : Direct o X)
    (bound : ∀i x,X i x→x.edge.extra≤b) (t : Int) :
    shift (relabelWords goodC goodD o b s X) t=relabelWords goodC goodD o b s X ↔ shift X t=X := by
  rw [←relabelWords_shift]
  constructor
  · intro h
    have eq := congrArg (relabelWords goodD goodC o b (fun j=>(s j).flip)) h
    rw [relabelWords_back goodC goodD o b s dir bound] at eq
    rw [relabelWords_back goodC goodD o b s (X:=shift X t)
      (fun i z h=>dir (i+t) z h) (fun i z h=>bound (i+t) z h)] at eq
    exact eq
  · exact congrArg _

/-- A gap in a direct-loop tiling consists of exactly one named loop.
This assertion uses the literal visit times, not an orbit-count equality. -/
theorem directGap {X : Words C} (tx : Tiled (lab C) X)
    (dir : Direct o X) (bound : ∀i x,X i x→x.edge.extra≤b)
    {i n} (G : Gap o X i n) :
    ∃ (j : Fin (b+1)) (k : Fin (counts C o b j)), X i (actual goodC o b ⟨j,k⟩) ∧ j.val+1=n := by
  obtain ⟨x,hx,sx⟩:=G.left
  obtain ⟨a,rfl⟩:=actual_image goodC o b sx (dir i x hx).2 (bound i x hx)
  rcases a with ⟨j,k⟩
  have H := gap_loop goodC o b tx j k hx
  have eq : j.val+1=n := by
    by_cases h : j.val+1<n
    · exact False.elim (G.interior _ (by omega) (by omega) H.right)
    · by_cases e : n<j.val+1
      · exact False.elim (H.interior _ (by have := G.pos; omega) (by omega) G.right)
      · omega
  exact ⟨j,k,hx,eq⟩

/-- Relabelling direct loops has its prescribed effect on based
periodic repetitions. This characterizes the correspondence on
all actual occurrences of the same words. -/
theorem relabelWords_corresponds {X : Words C} (tx : Tiled (lab C) X) (dir : Direct o X)
    (bound : ∀ i x,X i x→x.edge.extra≤b) (v : ShortBijections C D o (b+1))
    (prescribed : ∀ (j : Fin (b+1)) (k : Fin (counts C o b j)),
      (v (j.val+1) (by omega) (by have := j.isLt; omega)).act (loopBased (loop goodC o b j k))=
        loopBased (loop goodD o b j ((s j).act k))) :
    Corresponds v X (relabelWords goodC goodD o b s X) where
  visits := relabelWords_visits goodC goodD o b s dir bound
  intervals := by
    intro i n G hK Z eqZ
    obtain ⟨j,k,hx,eq⟩:=directGap goodC o b tx dir bound G
    subst n
    have z := G.segment_unique eqZ (loop_segment goodC o b tx j k hx)
    rw [z,prescribed]
    have h : relabelWords goodC goodD o b s X i (actual goodD o b ⟨j,(s j).act k⟩) :=
      ⟨⟨j,k⟩,hx,rfl⟩
    exact loop_segment goodD o b (relabelWords_tiled goodC goodD o b s tx dir bound) j (s j |>.act k) h

/-- The output is forced on every start of the intended tiling.
Surjectivity of the returned language need not be assumed separately. -/
theorem relabelWords_unique {X : Words C} {Y : Words D} (tx : Tiled (lab C) X)
    (ty : Tiled (lab D) Y) (dir : Direct o X) (bound : ∀ i x,X i x→x.edge.extra≤b)
    (v : ShortBijections C D o (b+1))
    (prescribed : ∀ (j : Fin (b+1)) (k : Fin (counts C o b j)),
      (v (j.val+1) (by omega) (by have := j.isLt; omega)).act (loopBased (loop goodC o b j k))=
        loopBased (loop goodD o b j ((s j).act k)))
    (h : Corresponds v X Y) : Y=relabelWords goodC goodD o b s X := by
  apply (relabelWords_tiled goodC goodD o b s tx dir bound).maximal ty
  rintro i z ⟨⟨j,k⟩,hx,rfl⟩
  have G := gap_loop goodC o b tx j k hx
  have hK : j.val+1≤b+1 := by have := j.isLt; omega
  have r := h.intervals G hK _ (loop_segment goodC o b tx j k hx)
  rw [prescribed] at r
  have q : (loopBased (loop goodD o b j ((s j).act k))).val 0
      (actual goodD o b ⟨j,(s j).act k⟩) := by simp [loopBased,loop,orbit]
  simpa only [Int.add_zero] using (r 0 (by omega) (by omega) _).mp q

#print axioms relabelWords_corresponds
#print axioms relabelWords_period
end
end SFTDimension.Rectangle.Retiming.HubRenewal
