import SFTDimension.Partition

/-!
One-sided state splittings are elementary strong shift equivalences.
We use integer-valued matrix products of the two incidence relations.
The uniqueness argument is needed to rule out multiplicities. Reversing
the two relations handles a past split with the same splicing argument.
-/
namespace SFTDimension.Williams
open Bipartite
noncomputable section
open Classical

variable {d e g : Nat}

private def Opp (R : Fin d → Fin e → Prop) (j : Fin e) (i : Fin d) : Prop := R i j

private structure Factors (R : Fin d → Fin e → Prop) (S : Fin e → Fin g → Prop)
    (T : Fin d → Fin g → Prop) : Prop where
  path : ∀ i j, T i j ↔ ∃ k, R i k ∧ S k j
  unique : ∀ i j k l, R i k → S k j → R i l → S l j → k = l

private theorem Factors.reverse {R : Fin d → Fin e → Prop} {S : Fin e → Fin g → Prop}
    {T : Fin d → Fin g → Prop} (h : Factors R S T) :
    Factors (Opp S) (Opp R) (Opp T) where
  path i j := by simp only [Opp,h.path,and_comm]
  unique i j k l a b c d := h.unique j i k l b a d c

private theorem one_path_sum (P : Fin e → Prop) [DecidablePred P]
    (one : ∀ k l, P k → P l → k = l) (xs : List (Fin e)) (nd : xs.Nodup) :
    (xs.map (fun k => if P k then 1 else 0)).sum =
      if ∃ k ∈ xs, P k then (1 : Nat) else 0 := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨nm,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih tail]
    by_cases h : P k
    · have hnot : ¬ ∃ l ∈ xs, P l := by
        rintro ⟨l,hl,pl⟩
        exact nm ((one l k pl h) ▸ hl)
      rw [if_pos h,if_neg hnot,if_pos ⟨k,List.mem_cons_self,h⟩]
    · have he : (∃ l ∈ k :: xs, P l) ↔ ∃ l ∈ xs, P l := by
        constructor
        · rintro ⟨l,hl,pl⟩
          rcases List.mem_cons.mp hl with rfl|hx
          · contradiction
          · exact ⟨l,hx,pl⟩
        · rintro ⟨l,hl,pl⟩
          exact ⟨l,List.mem_cons_of_mem k hl,pl⟩
      simp only [if_neg h,he,Nat.zero_add]

private theorem Factors.product {R : Fin d → Fin e → Prop} {S : Fin e → Fin g → Prop}
    {T : Fin d → Fin g → Prop} (h : Factors R S T) :
    (inc R).thenM (inc S) = inc T := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [← mult_cast,← mult_cast]
  apply congrArg Int.ofNat
  rw [mul_sum,mult_inc,h.path]
  let P (k : Fin e) := R i k ∧ S k j
  have term : (fun k => mult (inc R) i k * mult (inc S) k j) =
      fun k => if P k then 1 else 0 := by
    funext k
    by_cases a : R i k <;> by_cases b : S k j <;> simp [P,mult_inc,a,b]
  have nd : (List.finRange e).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  rw [term,one_path_sum P (fun k l a b => h.unique i j k l a.1 a.2 b.1 b.2) _ nd]
  simp [P]

variable {X Y : Type} {P Q : Part X} {f : X → Int → Y} {s : Int}

/-- Two observations made at the same time. -/
private def sync (P Q : Part X) (p : Fin P.size) (q : Fin Q.size) : Prop :=
  ∃ x t, P.obs x t = p ∧ Q.obs x t = q

/-- Two observations made one oriented step apart. -/
private def jump (P Q : Part X) (s : Int) (p : Fin P.size) (q : Fin Q.size) : Prop :=
  ∃ x t, P.obs x t = p ∧ Q.obs x (t+s) = q

private theorem jump_back (P : Part X) : Opp (jump P P (-1)) = P.rel := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,t,hj,hi⟩
    exact ⟨x,t + -1,hi,by rw [show t + -1 + 1 = t by omega,hj]⟩
  · rintro ⟨x,t,hi,hj⟩
    exact ⟨x,t+1,hj,by rw [show t + 1 + -1 = t by omega,hi]⟩

/-- The central symbol is shared, with the two neighbors supplied by
the appropriate sides. -/
private theorem splice (hs : s = 1 ∨ s = -1) (mp : P.Markov)
    (x y : X) (i j : Int) (he : P.obs x i = P.obs y j) :
    ∃ z, P.obs z 0 = P.obs x i ∧ P.obs z (-s) = P.obs x (i + -s) ∧
      P.obs z s = P.obs y (j+s) := by
  rcases hs with rfl|rfl
  · obtain ⟨z,left,right⟩ := mp x y i j he
    exact ⟨z,by simpa using left 0 (by omega),left _ (by omega),right _ (by omega)⟩
  · obtain ⟨z,left,right⟩ := mp y x j i he.symm
    exact ⟨z,by simpa using right 0 (by omega),right _ (by omega),left _ (by omega)⟩


private theorem project (h : Split P Q f s) {p : Fin P.size} {q : Fin Q.size}
    (a : sync P Q p q) {x : X} {i : Int} (b : Q.obs x i = q) : P.obs x i = p := by
  obtain ⟨y,j,hy,hq⟩ := a
  exact ((h x y i j).mp (b.trans hq.symm)).1.trans hy

/-- A P-edge determines its intermediate Q-name from its two P-names. -/
private theorem factors_P (kf : Known P f) (h : Split P Q f s) :
    Factors (sync P Q) (jump Q P s) (jump P P s) where
  path p r := by
    constructor
    · rintro ⟨x,t,hp,hr⟩
      exact ⟨Q.obs x t,⟨x,t,hp,rfl⟩,⟨x,t,rfl,hr⟩⟩
    · rintro ⟨q,a,x,t,hq,hr⟩
      exact ⟨x,t,project h a hq,hr⟩
  unique p r q q' a b c d := by
    obtain ⟨x,t,hq,hr⟩ := b
    obtain ⟨y,u,hq',hr'⟩ := d
    have same := (project h a hq).trans (project h c hq').symm
    exact hq.symm.trans (((h x y t u).mpr
      ⟨same,kf _ _ _ _ (hr.trans hr'.symm)⟩).trans hq')

/-- Conversely splice at the P-name between two Q-names. Existence
uses the Markov property. Uniqueness follows by projecting the new
Q-name at the endpoint of the step. -/
private theorem factors_Q (hs : s = 1 ∨ s = -1) (mp : P.Markov)
    (kf : Known P f) (h : Split P Q f s) :
    Factors (jump Q P s) (sync P Q) (jump Q Q s) where
  path q r := by
    constructor
    · rintro ⟨x,t,hq,hr⟩
      exact ⟨P.obs x (t+s),⟨x,t,hq,rfl⟩,⟨x,t+s,rfl,hr⟩⟩
    · rintro ⟨p,⟨x,t,hq,hp⟩,y,u,hp',hr⟩
      have center := hp.trans hp'.symm
      obtain ⟨z,h0,hl,ht⟩ := splice hs mp x y (t+s) u center
      rw [show t+s + -s = t by omega] at hl
      refine ⟨z,-s,?_,?_⟩
      · apply Eq.trans _ hq
        apply (h z x (-s) t).mpr
        exact ⟨hl,kf _ _ _ _ (by rw [show -s+s = 0 by omega,h0])⟩
      · rw [show -s+s = 0 by omega]
        apply Eq.trans _ hr
        apply (h z y 0 u).mpr
        exact ⟨h0.trans center,kf _ _ _ _ (by rw [Int.zero_add,ht])⟩
  unique q r p p' _ b _ d := by
    obtain ⟨x,t,hp,hr⟩ := b
    exact hp.symm.trans (project h d hr)

/-- A split reading one known observation one tick ahead or behind
has one pair of rectangular incidence factors. -/
theorem split_incidence {X Y : Type} {P Q : Part X} {f : X → Int → Y} {s : Int}
    (hs : s = 1 ∨ s = -1) (mp : P.Markov) (kf : Known P f) (h : Split P Q f s) :
    ∃ (R : Fin P.size → Fin Q.size → Prop) (S : Fin Q.size → Fin P.size → Prop),
      (inc R).thenM (inc S) = P.mat ∧ (inc S).thenM (inc R) = Q.mat := by
  have a := factors_P kf h
  have b := factors_Q hs mp kf h
  rcases hs with rfl|rfl
  · exact ⟨_,_,a.product,b.product⟩
  · have u := a.reverse.product
    have v := b.reverse.product
    rw [jump_back] at u v
    exact ⟨_,_,u,v⟩

theorem split_step {X Y : Type} {P Q : Part X} {f : X → Int → Y} {s : Int}
    (hs : s = 1 ∨ s = -1) (mp : P.Markov) (kf : Known P f) (h : Split P Q f s) :
    ∃ (R : Mat P.size Q.size) (S : Mat Q.size P.size), R.thenM S = P.mat ∧ S.thenM R = Q.mat := by
  obtain ⟨R,S,rs,sr⟩ := split_incidence hs mp kf h
  exact ⟨inc R,inc S,rs,sr⟩

theorem split_strong {X Y : Type} {P Q : Part X} {f : X → Int → Y} {s : Int}
    (hs : s = 1 ∨ s = -1) (mp : P.Markov) (kf : Known P f) (h : Split P Q f s) :
    Strong P.mat Q.mat := by
  obtain ⟨R,S,rs,sr⟩ := split_step hs mp kf h
  exact .step R S rs sr

/-- The actual oriented factors, not merely an existential factorization.
For a future split they regroup at the present time. -/
theorem split_future_factors {X Y : Type} {P Q : Part X} {f : X → Int → Y}
    (mp : P.Markov) (kf : Known P f) (h : Split P Q f 1) :
    (inc (fun p q => ∃ x t, P.obs x t = p ∧ Q.obs x t = q)).thenM
      (inc (fun q p => ∃ x t, Q.obs x t = q ∧ P.obs x (t+1) = p)) = P.mat ∧
    (inc (fun q p => ∃ x t, Q.obs x t = q ∧ P.obs x (t+1) = p)).thenM
      (inc (fun p q => ∃ x t, P.obs x t = p ∧ Q.obs x t = q)) = Q.mat :=
  ⟨(factors_P kf h).product,(factors_Q (.inl rfl) mp kf h).product⟩

/-- For a past split the factors are oriented from Q to P, so that
the inverse of the forward regrouping preserves physical time. -/
theorem split_past_factors {X Y : Type} {P Q : Part X} {f : X → Int → Y}
    (mp : P.Markov) (kf : Known P f) (h : Split P Q f (-1)) :
    (inc (fun q p => ∃ x t, P.obs x t = p ∧ Q.obs x t = q)).thenM
      (inc (fun p q => ∃ x t, Q.obs x t = q ∧ P.obs x (t+(-1)) = p)) = Q.mat ∧
    (inc (fun p q => ∃ x t, Q.obs x t = q ∧ P.obs x (t+(-1)) = p)).thenM
      (inc (fun q p => ∃ x t, P.obs x t = p ∧ Q.obs x t = q)) = P.mat := by
  have a := (factors_P kf h).reverse.product
  have b := (factors_Q (.inr rfl) mp kf h).reverse.product
  rw [jump_back] at a b
  exact ⟨b,a⟩

end
end SFTDimension.Williams
