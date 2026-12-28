import SFTDimension.SignedReps

/-!
An endpoint calibration lemma for signed long-root comparison:
adding edges never used by protected periodic words cannot alter
the canonical representative or its phase and ordinal label.
Use a fixed order of vertices and order-preserving inclusion of
the retained parallel edge names.

In a finite weighted prefix linearization, high-degree resets are
inactive below that duration, so independent lifts of signed high
coefficients can use exactly this common endpoint basis.
-/
namespace SFTDimension.Signed.Embed
open Bipartite PeriodicAction OrbitCount PeriodBound
noncomputable section

variable {d n : Nat} {A B : Mat d d} (E : Embed A B)

/-- All least-n points of the enlarged graph are retained. The
canonical representatives agree as a list, not just as sets of
cycles or up to shift. -/
theorem inactive_reps (all : ∀ x : Point B,Least x n→E.active n x=true) :
    (reps A n).map E.point=reps B n := by
  have eq : (reps A n).map E.point=(reps B n).filter (E.active n) := by
    rw [reps,reps,E.select_map _ (fun x hx=>mem_points.mp hx),E.points_map,
      E.select_filter _ (fun x hx=>mem_points.mp hx)]
  have he : (reps B n).filter (E.active n)=reps B n := by
    apply List.filter_eq_self.mpr
    intro x hx
    apply all
    exact mem_points.mp (select_mem hx)
  rwa [he] at eq

theorem inactive_count (all : ∀ x : Point B,Least x n→E.active n x=true) :
    count A n=count B n := by
  have h := congrArg List.length (inactive_reps E all)
  simpa only [List.length_map] using h

/-- The extension preserves the ORDINAL of every orbit label and
the EXACT selected representative, not merely a chosen orbit
identification. -/
theorem inactive_representative (all : ∀ x : Point B,Least x n→E.active n x=true)
    (i : Fin (count A n)) :
    E.point (representative A n i)=representative B n (i.cast (inactive_count E all)) := by
  unfold representative
  let l := reps A n
  let r := reps B n
  change E.point (l.get i)=r.get (i.cast _)
  have he := inactive_reps E all
  have h := congrArg (fun (l : List (Point B))=>l[i.val]?) he
  dsimp only at h
  rw [List.getElem?_map,List.getElem?_eq_getElem (by exact i.isLt),
    List.getElem?_eq_getElem (by change i.val<count B n; rw [←inactive_count E all]; exact i.isLt)] at h
  exact Option.some.inj h

theorem inactive_decode (all : ∀ x : Point B,Least x n→E.active n x=true) (p : Index A n) :
    E.point (decode A n p).val=(decode B n (reindex (inactive_count E all) p)).val := by
  change E.point ((representative A n p.1).shift p.2.val)=
    (representative B n (p.1.cast (inactive_count E all))).shift p.2.val
  rw [E.shift,inactive_representative E all]

#print axioms inactive_reps
#print axioms inactive_representative
#print axioms inactive_decode
end
end SFTDimension.Signed.Embed
