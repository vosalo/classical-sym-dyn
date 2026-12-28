import SFTDimension.MarkerGauge

/-! Gcd refinement on integer tokens, without factoring. Each nontrivial
pair refinement preserves products and strictly increases total length.
The number of tokens is bounded logarithmically by their product. -/
namespace SFTDimension.CoprimeTokens

def product : List Nat → Nat
  | [] => 1
  | x::xs => x*product xs

def Valid (l : List Nat) : Prop := ∀ t∈l, 1<t

def split (g x : Nat) : List Nat := if x/g=1 then [g] else [g,x/g]

theorem split_product {g x : Nat} (h : g∣x) : product (split g x)=x := by
  have e := Nat.mul_div_cancel' h
  unfold split
  split
  next q => simp [product]; simpa [q] using e
  next q => simpa [product] using e

theorem split_valid {g x : Nat} (hg : 1<g) (hx : 1<x) (h : g∣x) :
    Valid (split g x) := by
  have e := Nat.mul_div_cancel' h
  have nz : 0 < x/g := by
    by_cases q : x/g=0
    · simp [q] at e; omega
    · exact Nat.pos_of_ne_zero q
  unfold split
  split
  · intro t ht; simp at ht; simpa [ht] using hg
  next q =>
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact hg
    · omega

def pieces (a b x : Nat) : List Nat :=
  if x=a ∨ x=b then split (Nat.gcd a b) x else [x]

def refine (a b : Nat) (l : List Nat) : List Nat := l.flatMap (pieces a b)

theorem pieces_product (a b x : Nat) : product (pieces a b x)=x := by
  unfold pieces
  split
  next h =>
    apply split_product
    rcases h with rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  · simp [product]

theorem pieces_valid {a b x : Nat} (h : 1<Nat.gcd a b) (hx : 1<x) :
    Valid (pieces a b x) := by
  unfold pieces
  split
  next q =>
    apply split_valid h hx
    rcases q with rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  · intro t ht; simp at ht; simpa [ht] using hx

theorem product_append (l m : List Nat) : product (l++m)=product l*product m := by
  induction l with
  | nil => simp [product]
  | cons x l ih => simp [product,ih,Nat.mul_assoc]

theorem refine_product (a b : Nat) (l : List Nat) : product (refine a b l)=product l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [refine,List.flatMap_cons,product_append,pieces_product,product]
    exact congrArg (x*·) ih

theorem refine_valid {a b : Nat} {l : List Nat} (h : 1<Nat.gcd a b) (q : Valid l) :
    Valid (refine a b l) := by
  intro t ht
  obtain ⟨x,hx,ht⟩ := List.mem_flatMap.mp ht
  exact pieces_valid h (q _ hx) t ht

theorem pieces_nonempty (a b x : Nat) : 0 < (pieces a b x).length := by
  unfold pieces split
  split
  · split <;> simp only [List.length_cons,List.length_nil] <;> omega
  · simp only [List.length_cons,List.length_nil]; omega

theorem refine_ge (a b : Nat) (l : List Nat) : l.length ≤ (refine a b l).length := by
  induction l with
  | nil => simp [refine]
  | cons x l ih =>
    have h := pieces_nonempty a b x
    simp only [refine,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem refine_gt_of {a b : Nat} {l : List Nat} {x : Nat}
    (hx : x∈l) (q : 1<(pieces a b x).length) : l.length < (refine a b l).length := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    simp only [refine,List.flatMap_cons,List.length_append,List.length_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · have h := refine_ge a b l
      unfold refine at h
      omega
    · have h' := ih h
      unfold refine at h'
      have h := pieces_nonempty a b t
      omega

theorem refine_strict {a b : Nat} {l : List Nat} (ha : a∈l) (hb : b∈l)
    (ne : a≠b) : l.length < (refine a b l).length := by
  by_cases q : a / Nat.gcd a b = 1
  · have r : b / Nat.gcd a b ≠ 1 := by
      intro r
      have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
      have f := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
      simp [q] at e
      simp [r] at f
      exact ne (e.symm.trans f)
    exact refine_gt_of hb (by simp [pieces,split,r])
  · exact refine_gt_of ha (by simp [pieces,split,q])

theorem power_le_product {l : List Nat} (h : Valid l) : 2^l.length ≤ product l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have t := h x (by simp)
    have r := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons,Nat.pow_succ,product]
    calc
      2^l.length*2 ≤ product l*2 := Nat.mul_le_mul_right _ r
      _ = 2*product l := Nat.mul_comm _ _
      _ ≤ x*product l := Nat.mul_le_mul_right _ (by omega)

theorem length_bound {l : List Nat} (h : Valid l) (B : Nat)
    (bound : product l < 2^(B+1)) : l.length≤B := by
  have p := power_le_product h
  by_cases e : l.length≤B
  · exact e
  · have q : 2^(B+1) ≤ 2^l.length := Nat.pow_le_pow_right (by decide) (by omega)
    omega


def Good (l : List Nat) : Prop := ∀ a∈l, ∀ b∈l, a≠b → Nat.gcd a b=1

def badPairs (l : List Nat) : List (Nat×Nat) :=
  l.flatMap (fun a => (l.filter (fun b => decide (a≠b ∧ 1<Nat.gcd a b))).map (fun b => (a,b)))

theorem bad_mem {l : List Nat} {a b : Nat} :
    (a,b)∈badPairs l ↔ a∈l ∧ b∈l ∧ a≠b ∧ 1<Nat.gcd a b := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    have ex : x=a := congrArg Prod.fst e
    have ey : y=b := congrArg Prod.snd e
    subst x; subst y
    have f := List.mem_filter.mp hy
    exact ⟨hx,f.1,of_decide_eq_true f.2⟩
  · rintro ⟨ha,hb,hne,hg⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ⟨hne,hg⟩⟩,rfl⟩⟩

theorem good_of_empty {l : List Nat} (h : Valid l) (e : badPairs l=[]) : Good l := by
  intro a ha b hb ne
  have pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by have := h a ha; omega)
  by_cases q : Nat.gcd a b=1
  · exact q
  · have m := (bad_mem (l:=l)).mpr ⟨ha,hb,ne,by omega⟩
    rw [e] at m
    contradiction

def groupedRefine (a b : Nat) (ls : List (List Nat)) := ls.map (refine a b)

theorem grouped_products (a b : Nat) (ls : List (List Nat)) :
    (groupedRefine a b ls).map product = ls.map product := by
  simp [groupedRefine,List.map_map,Function.comp_def,refine_product]

theorem flatten_refine (a b : Nat) (ls : List (List Nat)) :
    (groupedRefine a b ls).flatten = refine a b ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [groupedRefine,refine,List.flatMap_append] at ih ⊢
                    exact ih

def run : Nat → List (List Nat) → List (List Nat)
  | 0, ls => ls
  | n+1, ls =>
    match badPairs ls.flatten with
    | [] => ls
    | (a,b)::_ => run n (groupedRefine a b ls)

theorem run_products (n : Nat) (ls : List (List Nat)) :
    (run n ls).map product = ls.map product := by
  induction n generalizing ls with
  | zero => rfl
  | succ n ih =>
    unfold run
    split
    · rfl
    · rw [ih,grouped_products]

theorem run_good (n : Nat) (ls : List (List Nat))
    (h : Valid ls.flatten) (bound : product ls.flatten < 2^(n+ls.flatten.length+1))
    (budget : ∀ l : List Nat, Valid l → product l=product ls.flatten → l.length≤n+ls.flatten.length) :
    Good (run (n+1) ls).flatten := by
  induction n generalizing ls with
  | zero =>
    unfold run
    split
    next eq => exact good_of_empty h eq
    next a b rest eq =>
      have m : (a,b)∈badPairs ls.flatten := by rw [eq]; simp
      obtain ⟨ha,hb,ne,hg⟩ := bad_mem.mp m
      have g := refine_valid hg h
      have l := refine_strict ha hb ne
      have u := budget _ g (refine_product _ _ _)
      omega
  | succ n ih =>
    unfold run
    split
    next eq => exact good_of_empty h eq
    next a b rest eq =>
      have m : (a,b)∈badPairs ls.flatten := by rw [eq]; simp
      obtain ⟨ha,hb,ne,hg⟩ := bad_mem.mp m
      have strict := refine_strict ha hb ne
      have e := refine_product a b ls.flatten
      apply ih
      · rw [flatten_refine]; exact refine_valid hg h
      · rw [flatten_refine,e]
        exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
      · intro l hl pl
        rw [flatten_refine,e] at pl
        rw [flatten_refine]
        have := budget l hl pl
        omega


theorem run_bounded (B : Nat) (ls : List (List Nat)) (h : Valid ls.flatten)
    (bound : product ls.flatten < 2^(B+1)) :
    Good (run (B+1) ls).flatten := by
  apply run_good B ls h
  · exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
  · intro l hl e
    have := length_bound hl B (by rw [e]; exact bound)
    omega

theorem run_valid (n : Nat) (ls : List (List Nat)) (h : Valid ls.flatten) :
    Valid (run n ls).flatten := by
  induction n generalizing ls with
  | zero => exact h
  | succ n ih =>
    unfold run
    split
    · exact h
    next a b rest eq =>
      have m : (a,b)∈badPairs ls.flatten := by rw [eq]; simp
      obtain ⟨_,_,_,hg⟩ := bad_mem.mp m
      apply ih
      rw [flatten_refine]
      exact refine_valid hg h

def initTokens (l : List Nat) : List (List Nat) :=
  l.map (fun x => if x=1 then [] else [x])

theorem init_products (l : List Nat) :
    (initTokens l).map product=l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [initTokens,List.map_cons] at ih ⊢
    rw [ih]
    by_cases h : x=1 <;> simp [h,product]

theorem init_valid (l : List Nat) (h : ∀ x∈l, 0<x) : Valid (initTokens l).flatten := by
  intro t ht
  obtain ⟨u,hu,ht⟩ := List.mem_flatten.mp ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  have p := h x hx
  by_cases q : x=1
  · simp [q] at ht
  · simp [q] at ht
    omega

/-- Input B is any bound for the sum of input bit lengths, expressed
as a bound on the product of the initTokensd tokens. Output lists
factor each original integer and have pairwise coprime distinct tokens. -/
theorem gcd_free (l : List Nat) (B : Nat) (h : ∀ x∈l, 0<x)
    (bound : product (initTokens l).flatten < 2^(B+1)) :
    let out := run (B+1) (initTokens l)
    out.map product=l ∧ Valid out.flatten ∧ Good out.flatten := by
  dsimp
  exact ⟨(run_products _ _).trans (init_products l),
    run_valid _ _ (init_valid l h),run_bounded _ _ (init_valid l h) bound⟩

end SFTDimension.CoprimeTokens
