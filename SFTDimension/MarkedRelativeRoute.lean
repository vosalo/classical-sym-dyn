import SFTDimension.ShiftedPositiveRoute
import SFTDimension.SupplierCoverAction

/-! A marked version of relative-buffer transport. The original signed
lists are data rather than being erased in a positive existence chain. -/
namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d w : Nat} {s : Fin d} {A B C : Counts d} {F : Family} {e : Fin d → Nat}

theorem ExitSupply.eventual_relative (h : ExitSupply s A) (a : Poly A)
    (b : RelativeBuffered F s e A) :
    ∃ n, ∀ q ≥ n, SelfSupply (F.prepared s e q A) := by
  obtain ⟨K,ready,fin,eq,_⟩ := b
  obtain ⟨na,ha⟩ := a
  obtain ⟨nk,hk⟩ := poly_of_good ready.good fin
  apply uniform_fin
  intro r
  by_cases hr : r=s
  · subst r
    obtain ⟨hp,hq,hc,_⟩ := F.pair
    refine ⟨0,fun q _ => ?_⟩
    let j : Edge d := ⟨s,s,F.consec-1⟩
    have H := ready.loops F.consec hp (by omega)
    have hpos : 0 < F.prepared s e q A j := by
      rw [F.supplier_fixed s e q A j rfl,←eq j rfl]
      change _ < K ⟨s,s,F.consec-1⟩
      omega
    exact ⟨⟨j,0,hpos⟩,rfl,rfl⟩
  · obtain ⟨t,ht⟩ := h r hr
    let n := na+nk+(t+1)+F.warm (e r)
    refine ⟨n+1,fun q hq => ?_⟩
    have he : 0 < K ⟨s,r,(t+1)-1⟩ := by
      rw [Nat.add_sub_cancel,eq _ rfl]; exact ht
    have hp := F.supplied s e q ready r r hr hr (t+1) n
      (by omega) he (by omega) (by omega)
    have hx := F.eventually_pos (e r) (n-(t+1)) (by omega)
    have H := F.cancel s e q (fun j hj => (eq j hj).symm) ⟨r,r,n⟩
    rw [ha _ (show na ≤ n by omega),hk _ (show nk ≤ n by omega),Int.sub_zero] at H
    have hpos : 0 < F.prepared s e q A ⟨r,r,n⟩ := by omega
    exact ⟨⟨⟨r,r,n⟩,0,hpos⟩,rfl,rfl⟩

inductive RelativeLongRoute (F : Family) (w : Nat) (s : Fin d) (e : Fin d → Nat) :
    Counts d→Counts d→Type where
  | done {X} (hx : RelativeBuffered F s e X) : RelativeLongRoute F w s e X X
  | step {X Y Z} (hx : RelativeBuffered F s e X) (p : LongStep w s X Y)
      (k : RelativeLongRoute F w s e Y Z) : RelativeLongRoute F w s e X Z

namespace RelativeLongRoute

def eval {G : Type} [AddCommGroup G] : {A C : Counts d} →
    RelativeLongRoute F w s e A C → (Nat → Fin d → G) → Nat → Fin d → G
  | _,_,.done _,z => z
  | _,_,.step _ p l,z => stepEval p (eval l z)

def Code {A C : Counts d} (r : RelativeLongRoute F w s e A C) (q : Nat)
    (g : Conj (F.prepared s e q A) (F.prepared s e q C)) : Prop :=
  match r with
  | .done _ => g = TilingIso.ident _
  | .step _ p k => ∃ j l, p.Code F e q j ∧ k.Code q l ∧ g = j.thenIso l

theorem transport (r : RelativeLongRoute F w s e A C) (a : Poly A)
    (exits : ExitSupply s A) :
    ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q A) ∧ Good (F.prepared s e q C) ∧
      SelfSupply (F.prepared s e q A) ∧ SelfSupply (F.prepared s e q C) ∧
      ∃ f : Conj (F.prepared s e q A) (F.prepared s e q C), r.Code q f ∧ Protects w f ∧
      ∀ (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q C))) k i,
        D.act J f (D.gen k i) = r.eval J.gen k i := by
  induction r with
  | done hx =>
    obtain ⟨n,h⟩ := exits.eventual_relative a hx
    obtain ⟨m,h'⟩ := hx.absorb a
    refine ⟨n+m,fun q hq => ⟨h' q (by omega),h' q (by omega),h q (by omega),h q (by omega),
      _,rfl,Protects.ident _,?_⟩⟩
    intro D J k i
    exact D.act_ident J (h q (by omega)) k i
  | @step A B C hx p l ih =>
    obtain ⟨n,h⟩ := exits.eventual_relative a hx
    obtain ⟨n',ha⟩ := hx.absorb a
    have pb := p.forget.poly a
    obtain ⟨m,h'⟩ := ih pb (exits.same p.forget.same)
    refine ⟨n+n'+m,fun q hq => ?_⟩
    have hd := h q (by omega)
    have ga := ha q (by omega)
    obtain ⟨gb,gc,hk,hj,f2,c2,h2,H⟩ := h' q (by omega)
    obtain ⟨f1,c1,h1⟩ := p.transport a ga gb
    refine ⟨ga,gc,hd,hj,_,⟨f1,f2,c1,c2,rfl⟩,h1.comp h2,?_⟩
    intro D J k i
    let K := Data.ofPoly (prepared_poly pb F s e q)
    rw [D.act_comp K J,Function.comp_apply,LongStep.code_action_supply p q c1 D K hd hk]
    unfold eval
    exact K.act_stepEval J f2 K.gen (eval l J.gen) (H K J) p k i

end RelativeLongRoute

variable {α β : Type} {E : α → Edge d} {H : β → Edge d}

theorem Data.act_relativeEval (D : Data E) (J : Data H) (f : TilingIso E H)
    (z : Nat → Fin d → Dim D.graph) (z' : Nat → Fin d → Dim J.graph)
    (h : ∀ k i, D.act J f (z k i)=z' k i) (r : RelativeLongRoute F w s e A C)
    (k : Nat) (i : Fin d) :
    D.act J f (r.eval z k i)=r.eval z' k i := by
  induction r generalizing k i with
  | done _ => exact h k i
  | step h p r ih =>
    unfold RelativeLongRoute.eval
    exact D.act_stepEval J f _ _ ih p k i

namespace RelativeLongRoute

/-- The actual, unprepared endpoint conjugacy has exactly the generator
substitutions of the original signed relative-buffer route. -/
theorem open_action (r : RelativeLongRoute F w s e A C)
    (fa : Retiming.FiniteTable A) (ha : F.Ready s e A) (hc : F.Ready s e C)
    (exits : ExitSupply s A) (D : Data (lab A)) (J : Data (lab C)) :
    ∃ (q : Nat) (prep : Conj A (F.prepared s e q A)) (tail : Conj C (F.prepared s e q C))
        (U V : List (Edge d))
        (g : Conj (F.prepared s e q A) (F.prepared s e q C)) (final : Conj A C),
      U.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode U prep ∧
      V.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode V tail ∧
      r.Code q g ∧ Protects w g ∧ final=(prep.thenIso g).thenIso tail.flip ∧
      ∀ k i, D.act J final (D.gen k i) = r.eval J.gen k i := by
  obtain ⟨q,u⟩ := r.transport (poly_of_good ha.good fa) exits
  obtain ⟨ga,gc,sa,sc,g,code,hg,H⟩ := u q (Nat.le_refl _)
  obtain ⟨prep,U,perm,cp,_⟩ := schedule_protected (w := 0) (A := A)
    ha.good ga (F.program s e q (List.finRange d))
    (by intro i hi j hj; rw [(F.member _ _ _ hj).2.1]; exact (F.member _ _ _ hi).1)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  obtain ⟨tail,V,permC,ct,_⟩ := schedule_protected (w := 0) (A := C)
    hc.good gc (F.program s e q (List.finRange d))
    (by intro i hi j hj; rw [(F.member _ _ _ hj).2.1]; exact (F.member _ _ _ hi).1)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  let K := Classical.choice (ExpansionCode.nonempty_data cp D)
  let L := Classical.choice (ExpansionCode.nonempty_data ct J)
  have row := (ExpansionCode.cover_action cp D K (K.cover_of_self sa)).2
  have rowC := (ExpansionCode.cover_action ct J L (L.cover_of_self sc)).2
  have inv (k : Nat) (i : Fin d) : L.act J tail.flip (L.gen k i)=J.gen k i := by
    rw [←rowC k i]
    exact J.act_left L tail _
  refine ⟨q,prep,tail,U,V,g,_,perm,cp,permC,ct,code,hg,rfl,?_⟩
  intro k i
  rw [D.act_comp L J,Function.comp_apply,D.act_comp K L,Function.comp_apply,row,H K L]
  exact L.act_relativeEval J tail.flip L.gen J.gen inv r k i

end RelativeLongRoute
end
end SFTDimension.MergeRouteAction

#print axioms SFTDimension.MergeRouteAction.ExitSupply.eventual_relative
#print axioms SFTDimension.MergeRouteAction.RelativeLongRoute.transport
#print axioms SFTDimension.MergeRouteAction.RelativeLongRoute.open_action
