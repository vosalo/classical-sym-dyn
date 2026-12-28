import SFTDimension.CommonHubPeriodicCount
import SFTDimension.MissingTrace

/-! Exact fixed counts of the named reset graph, not merely its
based-return graph, identify with the trace count of the original
presentation. -/
namespace SFTDimension.ReturnRenewal

open Bipartite SuffixMatchReset PeriodBound
variable {d H n : Nat} {A : Mat d d} (S : Spec A H)

theorem modIndex_next (pos : 0<n) (t : Int) :
    modIndex n pos (t+1)=Cyclic.index (modIndex n pos t) 1 := by
  let i := modIndex n pos t
  have iv : (i.val:Int)=t%n := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
  apply Fin.ext
  change ((t+1)%n).toNat=(i.val+1)%n
  have e : (t+1)%n = ((i.val:Int)+1)%n := by rw [iv,Int.emod_add_emod]
  rw [e]
  have en : ((i.val:Int)+1)%n=((i.val+1)%n:Nat) := by
    rw [Int.natCast_emod,Int.natCast_add,Int.natCast_one]
  rw [en,Int.toNat_natCast]

def ResetFixed (S : Spec A H) (n : Nat) :=
  {r : Spec.Route S // r.shift n=r}

def PointFixed (A : Mat d d) (n : Nat) :=
  {x : Point A // x.shift n=x}

def fixedEncode (x : PointFixed A n) : ResetFixed S n :=
  ⟨S.encode x.val,by rw [←S.encode_shift,x.property]⟩

theorem fixedEncode_inj : Function.Injective (fixedEncode S (n:=n)) := by
  intro x y he
  apply Subtype.ext
  have e := congrArg (fun r : ResetFixed S n => S.decode r.val) he
  simpa only [fixedEncode,S.decode_encode] using e

theorem fixedEncode_surj : Function.Surjective (fixedEncode S (n:=n)) := by
  intro r
  exact ⟨⟨S.decode r.val,(S.fixed_iff r.val n).mp r.property⟩,
    Subtype.ext (S.encode_decode r.val)⟩

def toCyclic (r : ResetFixed S n) : Cyclic (resetGraph S) n where
  vertex i := r.val.state i.val
  word i := r.val.edge i.val
  next i := by
    have H := r.val.step (i.val:Int)
    change S.Step (r.val.state i.val) (r.val.edge i.val) (r.val.state (↑((i.val+1)%n):Int))
    by_cases last : i.val+1=n
    · have eq := congrArg (fun x : Spec.Route S=>x.state 0) r.property
      change r.val.state (n+0)=r.val.state 0 at eq
      rw [Int.add_zero] at eq
      rw [last,Nat.mod_self,Int.natCast_zero]
      have lastInt : (i.val:Int)+1=n := by omega
      rw [lastInt,eq] at H
      exact H
    · rw [Nat.mod_eq_of_lt (by omega),Int.natCast_add,Int.natCast_one]
      exact H

theorem toCyclic_inj (pos : 0<n) : Function.Injective (toCyclic S (n:=n)) := by
  intro x y he
  have fixx := (S.fixed_iff x.val n).mp x.property
  have fixy := (S.fixed_iff y.val n).mp y.property
  have e : S.decode x.val=S.decode y.val := OrbitCount.window_eq pos fixx fixy (by
    intro i
    exact congrArg (fun z : Cyclic (resetGraph S) n=>z.word i) he)
  exact Subtype.ext ((S.encode_decode x.val).symm.trans ((congrArg S.encode e).trans (S.encode_decode y.val)))

def ofCyclic (pos : 0<n) (p : Cyclic (resetGraph S) n) : ResetFixed S n := by
  let r : Spec.Route S :=
    ⟨fun t => p.vertex (modIndex n pos t),fun t=>p.word (modIndex n pos t),fun t=>by
      change S.Step (p.vertex (modIndex n pos t)) (p.word (modIndex n pos t)) (p.vertex (modIndex n pos (t+1)))
      rw [modIndex_next]
      exact p.next _⟩
  refine ⟨r,?_⟩
  have ex (x y : Spec.Route S) (sv : x.state=y.state) (sw : x.edge=y.edge) : x=y := by
    cases x; cases y
    simp only at sv sw
    subst_vars; rfl
  apply ex
  · funext i; exact congrArg p.vertex (modIndex_period n pos i)
  · funext i; exact congrArg p.word (modIndex_period n pos i)

theorem ofCyclic_round (pos : 0<n) (p : Cyclic (resetGraph S) n) :
    toCyclic S (ofCyclic S pos p)=p := by
  apply Cyclic.ext
  · intro i
    exact congrArg p.vertex (modIndex_nat n pos i)
  · intro i
    exact congrArg p.word (modIndex_nat n pos i)

theorem toCyclic_surj (pos : 0<n) : Function.Surjective (toCyclic S (n:=n)) :=
  fun p=>⟨ofCyclic S pos p,ofCyclic_round S pos p⟩

theorem pointFixed_card (pos : 0<n) :
    Card (PointFixed A n) (MissingPeriod.trace (A.pow n)) := by
  apply Card.transport (Card.sigma d (fun v => Fin (mult (A.pow n) v v)) _
    (fun _=>Card.fin _)) (fun x => (⟨MissingPeriod.point A pos x.1 x.2,Walk.shift_repeat _ _⟩ : PointFixed A n))
  · rintro ⟨v,a⟩ ⟨w,b⟩ eq
    have h := congrArg Subtype.val eq
    have vw : v=w := by
      simpa only [MissingPeriod.point_src] using congrArg (fun x : Point A=>(x.word 0).src) h
    subst w
    have ab : a=b := MissingPeriod.point_injective A pos v h
    subst b; rfl
  · intro x
    obtain ⟨c,h⟩ := MissingPeriod.point_surjective pos x.property
    exact ⟨⟨(x.val.word 0).src,c⟩,Subtype.ext h⟩

/-- All fixed points of the reset graph are counted by the original
matrix trace. The proof uses the named graph, with no unspecified
multiplicity conversion. -/
theorem reset_cyclic_card (pos : 0<n) :
    Card (Cyclic (resetGraph S) n) (MissingPeriod.trace (A.pow n)) :=
  Card.transport (Card.transport (pointFixed_card pos) (fixedEncode S) (fixedEncode_inj S)
    (fixedEncode_surj S)) (toCyclic S) (toCyclic_inj S pos) (toCyclic_surj S pos)

def ResetAvoid (S : Spec A H) (n : Nat) :=
  {r : ResetFixed S n // ∀ i : Int, r.val.state i≠S.hub}

def toAvoid (x : ResetAvoid S n) : Cyclic.Avoid (resetGraph S) n :=
  ⟨toCyclic S x.val,fun i=>x.property i.val⟩

theorem toAvoid_inj (pos : 0<n) : Function.Injective (toAvoid S (n:=n)) :=
  fun _ _ he => Subtype.ext (toCyclic_inj S pos (congrArg Subtype.val he))

theorem toAvoid_surj (pos : 0<n) : Function.Surjective (toAvoid S (n:=n)) := by
  intro p
  refine ⟨⟨ofCyclic S pos p.val,fun i=>p.property (modIndex n pos i)⟩,Subtype.ext ?_⟩
  exact ofCyclic_round S pos p.val

end SFTDimension.ReturnRenewal
