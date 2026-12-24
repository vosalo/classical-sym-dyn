import SFTDimension.TransportRangeWitness

/-!
Recovering the matrices of an accepted ordered isomorphism. The extracted
shift equivalence satisfies the entire periodic feasibility condition. The
soundness of this positive answer does not use arithmetic completeness of
the input graph, nor positive dynamical realization.
-/

namespace SFTDimension.Signed.Network
open Effective FiniteImage OrbitCount
variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}

def invert (a : Data X X) : Data X X :=
  ⟨a.Q,a.P,a.l,a.k,by rw [Nat.add_comm]; exact a.h.flip⟩

theorem invert_val (a : Data X X) (i : Nat) (hi : 2 ≤ i) :
    chi (invert a).iso i = (i - chi a.iso i) % i :=
  (chi_ext (invert a).iso a.iso.flip rfl (by omega)).trans (Data.inverse a.iso i hi)

variable [DecidableEq Q] (M : Network X Y Q G)

def decode (o : M.Oriented) (h : M.sys.Reach M.goal) (a : Coset.Letter)
    (ha : a ∈ (M.coset h).alphabet) :
    {z : Data X X // ∀ i, 2 ≤ i → i < (counts X).length →
      signed i a.2 (Decision.Table.digit ((M.coset h).vector a) i) % i = chi z.iso i} :=
  have hidx : a.1 < M.loops.length := by
    simpa [coset] using ((M.coset h).mem_alphabet a).mp ha
  let u := M.loops[a.1]
  let p := (o h).2 u (List.getElem_mem _)
  let z := (u.positiveData p).val
  ⟨if a.2 then invert z else z,by
    intro i hi lo
    have e : (M.coset h).vector a = rowOf u := by simp [Coset.vector,coset,hidx,u]
    have v : chi z.iso i = u.val i := u.positiveData_val p (by omega)
    rw [e,rowOf_spec _ hi lo,← v,signed]
    split
    · rw [Nat.mod_eq_of_lt (chi_bound z.iso (n:=i) (by omega)),invert_val z i hi]
    · exact Nat.mod_eq_of_lt (chi_bound z.iso (n:=i) (by omega))⟩

def replay (o : M.Oriented) (h : M.sys.Reach M.goal) :
    (w : List Coset.Letter) → w ⊆ (M.coset h).alphabet →
      {t : Data X Y // Agrees (counts X) (count X) (M.coset h) w (chi t.iso)}
  | [],_ => ⟨((M.base h).positiveData (o h).1).val,by
      intro i hi lo _
      change Decision.Table.digit (rowOf (M.base h)) i % i = _
      rw [rowOf_spec _ hi lo,Nat.mod_eq_of_lt ((M.base h).bound (by omega))]
      exact ((M.base h).positiveData_val _ (by omega)).symm⟩
  | a::w,hw =>
    let u := replay o h w (List.cons_subset.mp hw).2
    let v := M.decode o h a (List.cons_subset.mp hw).1
    ⟨before v.val u.val,by
      intro i hi lo z
      rw [Coset.total,before_val _ _ (by omega),Nat.add_mod,u.property i hi lo z,
        v.property i hi lo,Nat.add_comm]⟩

theorem reaches_of_yes (large : Unmarked.tiny X ≠ true) (yes : M.run = true) :
    M.sys.Reach M.goal := by
  rw [run,Unmarked.test,if_neg large,StageCost.run_eq,Decision.Table.accept_iff] at yes
  obtain ⟨r,hr,_⟩ := yes
  obtain ⟨C,hC,_⟩ := (mem_rows _).mp hr
  unfold candidates at hC
  split at hC
  next h => exact (M.visited_iff _).mp h
  next => contradiction

def extract (x : Primitive X) (large : Unmarked.tiny X ≠ true)
    (o : M.Oriented) (yes : M.run = true) :
    {t : Data X Y // Feasible (count X) (chi t.iso)} :=
  let h := M.reaches_of_yes large yes
  let C := M.coset h
  let ms := moduli (counts X)
  let t := FiniteImage.table (counts X) [C]
  let ok := fun p : Row × List Coset.Letter => t.test p.1
  match found : (C.lifts ms).find? ok with
  | none => False.elim (by
      have hy := yes
      rw [run,Unmarked.test,if_neg large,StageCost.run_eq,M.candidate_reachable h,
        Decision.Table.accept_iff] at hy
      obtain ⟨r,hr,ht⟩ := hy
      have hr' : r ∈ keys (C.lifts ms) := by
        simpa [FiniteImage.table,C,ms] using hr
      obtain ⟨w,hw⟩ := mem_keys.mp hr'
      exact List.find?_eq_none.mp (show (C.lifts ms).find? ok = none from found) _ hw ht)
  | some (r,w) =>
    have mem : (r,w) ∈ C.lifts ms := List.mem_of_find?_eq_some found
    have hw := (C.system ms).witness (n:=volume ms - 1) mem
    let z := M.replay o h w hw.1
    ⟨z.val,by
      have test : ok (r,w) = true := List.find?_some found
      have pre : t.Prefix (count X) := stored _
      have m := (matches_iff pre C w (chi z.val.iso)).mpr z.property
      rw [hw.2.1] at m
      exact Decision.Table.feasible_of_test pre (Unmarked.tail x large [C]) m test⟩

theorem extract_passes (x : Primitive X) (large : Unmarked.tiny X ≠ true)
    (o : M.Oriented) (yes : M.run = true) :
    PeriodicMatch (count X) (chi (M.extract x large o yes).val.iso) :=
  (periodicMatch_iff _ _ (fun n (q : 2 ≤ n) => chi_bound _ (by omega))).mpr
    (M.extract x large o yes).property

end SFTDimension.Signed.Network
