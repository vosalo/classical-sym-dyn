import SFTDimension.RelativeRankDescent

/-! Audit bridge from the finite syntactic relation to the ordinary
normal closure of the ideal of polynomial elementary roots. No
K-theoretic theorem is used. -/
namespace SFTDimension.RelativeNormalPresentation
open LayerSymbol LayerSymbol.Poly
variable {J : Type} [DecidableEq J] {n : Nat}

structure HighConjugate (J : Type) (n : Nat) where
  stem : W J
  i : J
  j : J
  degree : Nat
  high : n<degree
  sign : Bool

def HighConjugate.word (c : HighConjugate J n) : W J :=
  c.stem * W.e c.i c.j c.degree c.sign * c.stem⁻¹

def product : List (HighConjugate J n) → W J
  | [] => 1
  | c::cs => c.word * product cs

def Exact (x y : W J) : Prop := ∀ v, x.act v=y.act v

theorem Exact.sym {x y : W J} (h : Exact x y) : Exact y x :=
  fun v=>(h v).symm

theorem Exact.trans {x y z : W J} (h : Exact x y) (k : Exact y z) : Exact x z :=
  fun v=>(h v).trans (k v)

theorem Exact.mul {x y u v : W J} (h : Exact x y) (k : Exact u v) : Exact (x*u) (y*v) := by
  intro t
  rw [act_mul,act_mul,h,k]

theorem Exact.inv {x y : W J} (h : Exact x y) : Exact x⁻¹ y⁻¹ := by
  intro v
  have E := h (y⁻¹.act v)
  rw [act_rev] at E
  have F := congrArg x⁻¹.act E
  rw [rev_act] at F
  exact F.symm

/-- An actual product of conjugates of signed monomial generators from
the ideal t^(n+1), up to full polynomial matrix equality. -/
def InNormal (x : W J) (n : Nat) : Prop :=
  ∃ cs : List (HighConjugate J n), Exact x (product cs)

theorem InNormal.exact {x y : W J} (h : Exact x y) (k : InNormal y n) : InNormal x n := by
  obtain ⟨cs,e⟩ := k
  exact ⟨cs,h.trans e⟩

theorem InNormal.one : InNormal (1:W J) n := ⟨[],fun _=>rfl⟩

private theorem product_append (cs ds : List (HighConjugate J n)) :
    Exact (product (cs++ds)) (product cs*product ds) := by
  induction cs with
  | nil => exact fun _=>rfl
  | cons c cs ih =>
    intro v
    change c.word.act ((product (cs++ds)).act v) =
      c.word.act ((product cs).act ((product ds).act v))
    rw [ih,act_mul]

theorem InNormal.mul {x y : W J} (h : InNormal x n) (k : InNormal y n) : InNormal (x*y) n := by
  obtain ⟨cs,e⟩ := h
  obtain ⟨ds,f⟩ := k
  exact ⟨cs++ds,(e.mul f).trans (product_append cs ds).sym⟩

def HighConjugate.neg (c : HighConjugate J n) : HighConjugate J n :=
  {c with sign:=!c.sign}

theorem HighConjugate.neg_exact (c : HighConjugate J n) : Exact c.neg.word c.word⁻¹ := by
  intro v
  change (c.stem*W.e c.i c.j c.degree (!c.sign)*c.stem⁻¹).act v =
    ((c.stem*W.e c.i c.j c.degree c.sign*c.stem⁻¹)⁻¹).act v
  change c.stem.act ((W.e c.i c.j c.degree (!c.sign)).act (c.stem⁻¹.act v)) =
    c.stem⁻¹⁻¹.act ((W.e c.i c.j c.degree (!c.sign)).act (c.stem⁻¹.act v))
  rw [rev_rev]

private theorem product_inv (cs : List (HighConjugate J n)) :
    Exact (product (cs.reverse.map HighConjugate.neg)) (product cs)⁻¹ := by
  induction cs with
  | nil => exact fun _=>rfl
  | cons c cs ih =>
    rw [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    apply (product_append _ _).trans
    intro v
    change (product (cs.reverse.map HighConjugate.neg)).act (c.neg.word.act v) =
      (product cs)⁻¹.act (c.word⁻¹.act v)
    rw [ih,c.neg_exact]

theorem InNormal.inv {x : W J} (h : InNormal x n) : InNormal x⁻¹ n := by
  obtain ⟨cs,e⟩ := h
  exact ⟨cs.reverse.map HighConjugate.neg,e.inv.trans (product_inv cs).sym⟩

def HighConjugate.conjugate (c : HighConjugate J n) (p : W J) : HighConjugate J n :=
  {c with stem:=p*c.stem}

private theorem product_conjugate (cs : List (HighConjugate J n)) (p : W J) :
    Exact (product (cs.map (fun c=>c.conjugate p))) (p*product cs*p⁻¹) := by
  induction cs with
  | nil =>
    intro v; change v=p.act (p⁻¹.act v); rw [act_rev]
  | cons c cs ih =>
    intro v
    change p.act (c.stem.act ((W.e c.i c.j c.degree c.sign).act
      (c.stem⁻¹.act (p⁻¹.act ((product (cs.map (fun c=>c.conjugate p))).act v))))) =
      p.act (c.stem.act ((W.e c.i c.j c.degree c.sign).act
      (c.stem⁻¹.act ((product cs).act (p⁻¹.act v)))))
    rw [ih,act_mul,act_mul,rev_act]

theorem InNormal.conjugate {x : W J} (h : InNormal x n) (p : W J) : InNormal (p*x*p⁻¹) n := by
  obtain ⟨cs,e⟩ := h
  refine ⟨cs.map (fun c=>c.conjugate p),?_⟩
  apply Exact.trans ?_ (product_conjugate cs p).sym
  intro v
  rw [act_mul,act_mul,act_mul,act_mul,e]

theorem InNormal.high (i j : J) (q : Nat) (hq : n<q) : InNormal (E i j q) n :=
  ⟨[⟨1,i,j,q,hq,false⟩],fun _=>rfl⟩

/-- Every equation in the ordinary syntactic quotient is exactly an
equation modulo the normal closure, not modulo all high jets. -/
theorem rel_to_normal {x y : W J} (h : Rel n false x y) : InNormal (x*y⁻¹) n := by
  induction h with
  | exactEq e =>
    apply InNormal.exact (y:=1) ?_ InNormal.one
    intro v
    rw [act_mul,e,act_rev,act_one]
  | high i j q hq =>
    exact InNormal.exact (fun _=>rfl) (InNormal.high i j q hq)
  | swap _ _ _ _ _ bad _ => contradiction
  | sym h ih =>
    apply InNormal.exact ?_ ih.inv
    rename_i X Y
    intro v
    change Y.act (X⁻¹.act v) = Y⁻¹⁻¹.act (X⁻¹.act v)
    rw [rev_rev]
  | join h g ih ig =>
    apply InNormal.exact ?_ (ih.mul ig)
    intro v
    simp only [act_mul,rev_act]
  | mul h g ih ig =>
    rename_i x y u v
    apply InNormal.exact (y:=(x*(u*v⁻¹)*x⁻¹)*(x*y⁻¹)) ?_
      ((ig.conjugate x).mul ih)
    intro z
    change x.act (u.act (v⁻¹.act (y⁻¹.act z))) =
      x.act (u.act (v⁻¹.act (x⁻¹.act (x.act (y⁻¹.act z)))))
    rw [rev_act]

theorem HighConjugate.rel (c : HighConjugate J n) : Rel n false c.word 1 := by
  have h := Rel.high (n:=n) (extra:=false) c.i c.j c.degree c.high
  have root : Rel n false (W.e c.i c.j c.degree c.sign) 1 := by
    cases e : c.sign
    · exact h
    · exact (h.neg).join (.exactEq fun _=>rfl)
  exact ((Rel.mul (Rel.mul (.r c.stem) root) (.r c.stem⁻¹))).join
    (.exactEq fun v=>by rw [act_mul,act_mul,act_one,act_rev,act_one])

theorem product_rel (cs : List (HighConjugate J n)) : Rel n false (product cs) 1 := by
  induction cs with
  | nil => exact .r _
  | cons c cs ih =>
    exact (c.rel.mul ih).join (.exactEq fun _=>rfl)

theorem normal_to_rel {x : W J} (h : InNormal x n) : Rel n false x 1 := by
  obtain ⟨cs,e⟩ := h
  exact (Rel.exactEq e).join (product_rel cs)

theorem rel_iff_normal {x y : W J} : Rel n false x y ↔ InNormal (x*y⁻¹) n := by
  constructor
  · exact rel_to_normal
  · intro h
    have e := (normal_to_rel h).mul (.r y)
    exact (Rel.exactEq (fun v=>by rw [act_mul,act_mul,rev_act])).join
      (e.join (.exactEq fun _=>rfl))

#print axioms rel_iff_normal
end SFTDimension.RelativeNormalPresentation
