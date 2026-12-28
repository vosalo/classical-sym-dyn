import SFTDimension.SignedWordBounds

/-! Any exact delayed word on the normalized presentation can be
compiled into a genuine signed SSE walk on a sufficiently large
countdown clock. Both signs and both multiplication sides are
included, without changing the shift time. -/
namespace SFTDimension.Signed.Countdown
open LayerSymbol.Poly DelaySort LeftRoot LeftClock CutStrip
variable {d H : Nat}

def Realizes.narrow {pos : 0<H} {M N : Table d} {b c : Nat} {F : Fin d→Expr d}
    (p : Realizes pos M N b F) (le : c≤b) : Realizes pos M N c F where
  product := p.product
  lag := p.lag
  walk := p.walk
  action := p.action
  cost_zero n hn hc := p.cost_zero n hn (Nat.lt_of_lt_of_le hc le)

def Realizes.changeExpr {pos : 0<H} {M N : Table d} {b : Nat} {F G : Fin d→Expr d}
    (p : Realizes pos M N b F) (eq : ∀ i,(F i).coeff=(G i).coeff) : Realizes pos M N b G where
  product := p.product
  lag := p.lag
  walk := p.walk
  action i := (p.action i).trans (Expr.same_of_coeff _ _ (eq i))
  cost_zero := p.cost_zero

def Realizes.identity (pos : 0<H) (M : Table d) (b : Nat) :
    Realizes pos M M b identExpr where
  product := integral (Mat.id _)
  lag := 0
  walk := .nil _
  action i := by
    change StageEq (clock pos M) 0 (baseVec pos i) 0 (baseVec pos i)
    exact StageEq.refl _ _ _
  cost_zero _ _ _ := rfl

@[simp] theorem Expr.subst_ident (X : Expr d) : X.subst identExpr=X := by
  induction X with
  | base=>rfl
  | zero=>rfl
  | plus x y hx hy=>simp [Expr.subst,hx,hy]
  | neg x hx=>simp [Expr.subst,hx]
  | delay a x hx=>simp [Expr.subst,hx]

theorem left_word_realizes (pos : 0<H) {b : Nat} (hb : 0<b)
    {w : W (Fin d)} (late : Delayed b w) (M : Table d) (D : Nat)
    (boundM : TableBound M D) (size : D+2*wordDegree w+1≤H) :
    Nonempty (Realizes pos M (leftTable w M) b (wordExpr w)) := by
  induction late generalizing M D with
  | one=> simpa only [leftTable_one,wordExpr] using Nonempty.intro (Realizes.identity pos M b)
  | e i j a s hp=>
    change D+2*a+1≤H at size
    have ha : 0<a := by omega
    have fit : a<H := by omega
    by_cases ne:i=j
    · subst j
      rw [left_diag,wordExpr,if_pos rfl]
      exact ⟨Realizes.identity pos M b⟩
    · cases s
      · rw [left_positive M i j ha ne,wordExpr,if_neg ne]
        obtain ⟨p⟩:=realize_left pos fit ha ne (M:=M)
          (fun v h hh=>boundM j v h (by omega))
        exact ⟨p.narrow hp⟩
      · let N:=leftTable (.e i j a true) M
        have boundN : TableBound N (D+a) := leftTable_bound boundM (.e i j a true)
        have eq : LeftRoot.update N i j a=M := by
          rw [←left_positive N i j ha ne]
          exact leftTable_inv hb (.e i j a true hp) M
        obtain ⟨p⟩:=realize_left_inverse pos fit ha ne (M:=N)
          (fun v h hh=>boundN j v h (by omega))
        rw [eq] at p
        rw [wordExpr,if_neg ne]
        exact ⟨p.narrow hp⟩
  | @mul u v lu lv hu hv=>
    change D+2*(wordDegree u+wordDegree v)+1≤H at size
    obtain ⟨p⟩:=hv M D boundM (by omega)
    obtain ⟨q⟩:=hu (leftTable v M) (D+wordDegree v) (leftTable_bound boundM v) (by omega)
    rw [leftTable_mul hb lv]
    simpa only [wordExpr, Nat.min_self] using Nonempty.intro (p.then q)

theorem right_word_realizes (pos : 0<H) {b : Nat} (hb : 0<b)
    {w : W (Fin d)} (late : Delayed b w) (M : Table d) (D : Nat)
    (boundM : TableBound M D) (size : D+2*wordDegree w+1≤H) :
    Nonempty (Realizes pos M (rightTable w M) b identExpr) := by
  induction late generalizing M D with
  | one=>simpa only [rightTable_one] using Nonempty.intro (Realizes.identity pos M b)
  | e i j a s hp=>
    change D+2*a+1≤H at size
    have ha : 0<a := by omega
    have fit : a≤H := by omega
    by_cases ne:i=j
    · subst j; rw [right_diag]; exact ⟨Realizes.identity pos M b⟩
    · cases s
      · rw [right_positive M i j ha ne]
        obtain ⟨p⟩:=realize_right pos fit ha ne (M:=M)
          (fun i j h hh=>boundM i j h (by omega))
        exact ⟨p.narrow hp⟩
      · let N:=rightTable (.e i j a true) M
        have boundN : TableBound N (D+a) := rightTable_bound boundM (.e i j a true)
        have eq : RightRoot.update N i j a=M := by
          rw [←right_positive N i j ha ne]
          exact rightTable_inv hb (.e i j a true hp) M
        obtain ⟨p⟩:=realize_right_inverse pos fit ha ne (M:=N)
          (fun i j h hh=>boundN i j h (by omega))
        rw [eq] at p
        exact ⟨p.narrow hp⟩
  | @mul u v lu lv hu hv=>
    change D+2*(wordDegree u+wordDegree v)+1≤H at size
    obtain ⟨p⟩:=hu M D boundM (by omega)
    obtain ⟨q⟩:=hv (rightTable u M) (D+wordDegree u) (rightTable_bound boundM u) (by omega)
    rw [rightTable_mul hb lu]
    simpa only [Expr.subst_ident,Nat.min_self] using Nonempty.intro (p.then q)

#print axioms left_word_realizes
#print axioms right_word_realizes
end SFTDimension.Signed.Countdown
