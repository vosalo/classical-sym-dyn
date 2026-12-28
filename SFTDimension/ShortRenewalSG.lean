import SFTDimension.ShortRenewalEmbedding
import SFTDimension.EmbeddedPeriodicSG

/-!
Arbitrary interval substitutions on the short hub-hitting subset
become ordinary parallel-edge renamings after an auxiliary drain.
This theorem is about the actual periodic points of the ORIGINAL
unit presentation, not abstract counts or chosen root phases.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open Periodic PeriodicAction RenewalCountdown
noncomputable section

variable {d b : Nat} {A : Counts d} {o : Fin d}
variable (good : Good A) (o : Fin d) (b : Nat)
variable (s : ∀ j : Fin (b+1),Perm (Fin (counts A o b j)))

def rename : BlockIso (RenewalCountdown.graph (counts A o b)) (RenewalCountdown.graph (counts A o b)) :=
  RenameSG.code (relabelling s)

theorem name_right (a : RenewalCountdown.Name (counts A o b)) :
    renameName s (renameName (fun j=>reverse (s j)) a)=a := by
  rcases a with ⟨j,k⟩
  change (⟨j,(s j).act ((s j).undo k)⟩ : RenewalCountdown.Name _)=⟨j,k⟩
  rw [(s j).right]

theorem rename_write (x : Point (RenewalCountdown.graph (counts A o b)))
    {Y : Words A} (ty : Tiled (lab A) Y)
    (sub : ∀ i a,write good o b x i (actual good o b a) →
      Y i (actual good o b (renameName s a))) :
    write good o b ((rename o b s).act x)=Y := by
  apply Eq.symm
  apply (write_tiled good o b _).maximal ty
  rintro i z ⟨c,hc,rfl⟩
  let a := renameName (fun j=>reverse (s j)) c
  have eq : renameName s a=c := name_right o b s c
  rw [←eq] at hc ⊢
  have hx := (relabelling_starts s x i a).mp hc
  exact sub i a ((write_starts good o b x i a).mpr hx)

private theorem orbit_zero (M : Mat d d) : OrbitCount.count M 0=0 := by
  have e : OrbitCount.points M 0=[] := by
    cases h : OrbitCount.points M 0 with
    | nil=>rfl
    | cons x l =>
      have mem : x∈OrbitCount.points M 0 := by rw [h]; simp
      have z := (OrbitCount.mem_points.mp mem).1
      omega
  unfold OrbitCount.count OrbitCount.reps
  rw [e]
  rfl

variable {e : Nat} {M : Mat e e} {u : e≤d}
variable (p : TilingIso (unit M u) (lab A))

def rawIndex (j : Nat) (x : PeriodicAction.Index M j) := Supply.toRaw p (OrbitCount.decode M j x).val

theorem rawIndex_tiled (j : Nat) (x : PeriodicAction.Index M j) :
    Tiled (lab A) (rawIndex p j x) := p.good (Rectangle.tiled _ u)

theorem rawIndex_inj (j : Nat) : Function.Injective (rawIndex p j) := by
  intro x y h
  apply OrbitCount.decode_injective M j
  apply Subtype.ext
  exact Supply.toRaw_inj p h

theorem rawIndex_embed (j : Nat) (x : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) j) :
    rawIndex p j (embedIndex good o b p j x)=write good o b (OrbitCount.decode _ j x).val := by
  unfold rawIndex
  rw [embedIndex_spec,embedPoint_spec]

theorem rawIndex_rename (j : Nat) (x : PeriodicAction.Index (RenewalCountdown.graph (counts A o b)) j) :
    rawIndex p j (embedIndex good o b p j ((action (rename o b s) j).act x))=
      write good o b ((rename o b s).act (OrbitCount.decode _ j x).val) := by
  rw [rawIndex_embed]
  have z := action_spec (rename o b s) j x
  have e : count_eq (rename o b s) j=rfl := Subsingleton.elim _ _
  rw [e] at z
  exact congrArg (write good o b) z

/-- At each protected degree, a permutation of the original orbit
coordinates has zero SG if it fixes the hub-avoiding points and
substitutes independently by one lengthwise permutation on the
auxiliary direct-loop names. The premise states actual timed named
substitution (no prescribed choice of periodic representatives).
This theorem is invariant under the initial ambient chart. -/
theorem neutral_short_sg (short : HubPaddingSupply.ReturnPrefix.NoShortEntries A o (b+1))
    (v : System (OrbitCount.count M)) {n : Nat} (hn : 0<n) (nb : n≤b+1)
    (away : ∀ j,0<j→j≤n→∀ x,(¬∃ t,Visit o (rawIndex p j x) t)→(v j).act x=x)
    (sub : ∀ j,0<j→j≤n→∀ x,(∃ t,Visit o (rawIndex p j x) t)→
      ∀ i a,rawIndex p j x i (actual good o b a) →
        rawIndex p j ((v j).act x) i (actual good o b (renameName s a))) :
    sg v n=0 := by
  let P := action (rename o b s)
  have he := extension_sg (embedIndex good o b p)
    (embedIndex_inj good o b p) (embedIndex_step good o b p) (by rw [orbit_zero,orbit_zero]; omega)
    P (commutes (rename o b s)) v hn (by
      intro j hj hN x
      apply rawIndex_inj p j
      rw [rawIndex_rename]
      apply Eq.symm
      apply rename_write good o b s _ (rawIndex_tiled p _ _)
      intro i a ha
      apply sub j hj hN _ ((embedIndex_image good o b p short (by omega) _).mp ⟨x,rfl⟩)
      rw [rawIndex_embed]
      exact ha) (by
      intro j hj hN y out
      apply away j hj hN y
      intro hit
      obtain ⟨x,eq⟩ := (embedIndex_image good o b p short (by omega) y).mpr hit
      exact out x eq)
  rw [he]
  exact RenameSG.vanishes _ n hn

#print axioms rename_write
#print axioms neutral_short_sg
end
end SFTDimension.Rectangle.Retiming.HubRenewal
