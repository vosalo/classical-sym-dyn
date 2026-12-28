import SFTDimension.SignedExpressionCoefficients

/-! Interpretation into the existing exact polynomial-word algebra,
rather than a new notion of polynomial equivalence. -/
namespace SFTDimension.Signed.Countdown
open LayerSymbol.Poly
variable {d H : Nat}

theorem word_add (w : W (Fin d)) (x y : V (Fin d)) :
    w.act (fun i n=>x i n+y i n) = fun i n=>w.act x i n+w.act y i n := by
  induction w generalizing x y with
  | one=>rfl
  | e i j p s=>
    funext k n
    simp only [W.act]
    split <;> cases s <;> simp <;> omega
  | mul u v hu hv=>
    simp only [W.act,Function.comp_apply,hv,hu]

theorem word_neg (w : W (Fin d)) (x : V (Fin d)) :
    w.act (fun i n=>-x i n) = fun i n=>-w.act x i n := by
  induction w generalizing x with
  | one=>rfl
  | e i j p s=>
    funext k n
    simp only [W.act]
    split <;> cases s <;> simp <;> omega
  | mul u v hu hv=>
    simp only [W.act,Function.comp_apply,hv,hu]

theorem word_zero (w : W (Fin d)) : w.act (fun _ _=>0)=fun _ _=>0 := by
  induction w with
  | one=>rfl
  | e i j p s=>funext k n; simp [W.act]
  | mul u v hu hv=>simp [W.act,hv,hu]

theorem word_delay (w : W (Fin d)) (x : V (Fin d)) (a : Nat) :
    w.act (coefficientDelay a x)=coefficientDelay a (w.act x) := by
  induction w generalizing x with
  | one=>rfl
  | e i j p s=>
    funext k n
    by_cases q:a≤n
    · by_cases h : k=i ∧ i≠j ∧ p≤n-a
      · have h' : k=i ∧ i≠j ∧ p≤n := ⟨h.1,h.2.1,by omega⟩
        have h'' : a≤n-p := by omega
        simp only [W.act,coefficientDelay,if_pos q,if_pos h,if_pos h',if_pos h'']
        rw [show n-p-a=n-a-p by omega]
      · by_cases h' : k=i ∧ i≠j ∧ p≤n
        · have e : ¬ a≤n-p := by intro z; apply h; exact ⟨h'.1,h'.2.1,by omega⟩
          have k4 : ¬ p≤n-a := by omega
          simp [W.act,coefficientDelay,q,h',e,k4]
        · simp [W.act,coefficientDelay,q,h,h']
    · simp only [W.act,coefficientDelay,if_neg q]
      have h : ¬ a≤n-p := by omega
      simp [h]
  | mul u v hu hv=>simp only [W.act,Function.comp_apply,hv,hu]

theorem root_coeff (negated : Bool) (a : Nat) (i j k : Fin d) (ne : i≠j) :
    (rootExpr negated a i j k).coeff=(W.e i j a negated).act (coefficientBase k) := by
  funext u p
  by_cases q:k=j <;> by_cases t:u=i <;> by_cases h:a≤p <;>
    cases negated <;>
    simp [rootExpr,q,t,h,Expr.coeff,coefficientBase,coefficientDelay,W.act,ne,eq_comm] <;> omega

theorem diag_word (i : Fin d) (p : Nat) (s : Bool) (v : V (Fin d)) :
    (W.e i i p s).act v=v := by funext j n; simp [W.act]

/-- Word order is the convention of W.act: u*v acts first by v and
then by u. The expression product makes that order explicit. -/
def wordExpr : W (Fin d) → Fin d→Expr d
  | .one=>identExpr
  | .e i j p s=>if i=j then identExpr else rootExpr s p i j
  | .mul u v=>fun k=>(wordExpr v k).subst (wordExpr u)

theorem coeff_subst_of_base (w : W (Fin d)) (F : Fin d→Expr d)
    (base : ∀ i,(F i).coeff=w.act (coefficientBase i)) (X : Expr d) :
    (X.subst F).coeff=w.act X.coeff := by
  induction X with
  | base i=>exact base i
  | zero=>exact (word_zero w).symm
  | plus x y hx hy=>simp only [Expr.subst,Expr.coeff,hx,hy,word_add]
  | neg x hx=>simp only [Expr.subst,Expr.coeff,hx,word_neg]
  | delay a x hx=>simp only [Expr.subst,Expr.coeff,hx,word_delay]

theorem wordExpr_coeff (w : W (Fin d)) (k : Fin d) :
    (wordExpr w k).coeff=w.act (coefficientBase k) := by
  induction w generalizing k with
  | one=>rfl
  | e i j p s=>
    by_cases q:i=j
    · subst j; rw [diag_word]; simp [wordExpr,identExpr,Expr.coeff]
    · rw [wordExpr,if_neg q,root_coeff s p i j k q]
  | mul u v hu hv=>
    rw [wordExpr,coeff_subst_of_base u (wordExpr u) hu,hv]
    rfl

theorem Expr.subst_word (X : Expr d) (w : W (Fin d)) :
    (X.subst (wordExpr w)).coeff=w.act X.coeff :=
  coeff_subst_of_base w _ (wordExpr_coeff w) X

theorem realizes_word_action {pos : 0<H} {M N : Table d} {b : Nat}
    {F : Fin d→Expr d} (p : Realizes pos M N b F) (w : W (Fin d))
    (eq : ∀ i,(F i).coeff=w.act (coefficientBase i)) :
    ∀ i,same (clock pos N) (push p.walk (0,baseVec pos i))
      ((wordExpr w i).eval (clock pos N) (baseVec pos)) := by
  intro i
  exact (p.action i).trans (Expr.same_of_coeff _ _ ((eq i).trans (wordExpr_coeff w i).symm))

theorem same_cost_of_polynomial_action {pos : 0<H} {M N : Table d} {b c : Nat}
    {F G : Fin d→Expr d} (p : Realizes pos M N b F) (q : Realizes pos M N c G)
    (eq : ∀ i,(F i).coeff=(G i).coeff) (n : Nat) (hn : 0<n) :
    p.walk.value n=q.walk.value n := by
  apply p.walk.independent_base pos M q.walk hn
  intro i
  simpa only [push,baseVec,Nat.zero_add] using (p.action i).trans ((Expr.same_of_coeff _ _ (eq i)).trans (q.action i).symm)

#print axioms wordExpr_coeff
#print axioms Expr.subst_word
#print axioms same_cost_of_polynomial_action
end SFTDimension.Signed.Countdown
