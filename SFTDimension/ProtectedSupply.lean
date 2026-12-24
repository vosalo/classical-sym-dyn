import SFTDimension.ProtectedTiling

/-! Common supply preparation preserves the lower duration bound of the
transported moves. For a closed route, the resulting recoding fixes the
original short-period points after undoing the preparation. -/
namespace SFTDimension.Rectangle.Positive
open SFTDimension.Supply
open SFTDimension.Rectangle.Retiming (FiniteTable)
variable {d w : Nat} {s : Fin d} {A B X Y Z : Counts d}
    {P N L : List (Edge d)} {F : Family} {e : Fin d → Nat}

/-- The signed multiset of selected edge types is independent of their
contributions to the count table. In particular cancellation preserves
every integer-valued evaluation, including each type multiplicity. -/
def signedWeight (P N : List (Edge d)) (f : Edge d → Int) : Int :=
  (P.map f).sum - (N.map f).sum

private theorem sum_map_perm {α : Type} {L K : List α} (p : L.Perm K)
    (f : α → Int) : (L.map f).sum = (K.map f).sum := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans p q hp hq => exact hp.trans hq

theorem cancelLists_exact (P N : List (Edge d)) :
    ∃ U V : List (Edge d), U.Sublist P ∧ V.Sublist N ∧ (∀ i ∈ U, i ∉ V) ∧
      ∀ f : Edge d → Int, signedWeight U V f = signedWeight P N f := by
  induction P generalizing N with
  | nil => exact ⟨[],N,.slnil,List.Sublist.refl N,by simp,fun _ => rfl⟩
  | cons i l ih =>
    by_cases h : i ∈ N
    · obtain ⟨U,V,u,v,k,e⟩ := ih (N.erase i)
      refine ⟨U,V,u.cons i,v.trans List.erase_sublist,k,?_⟩
      intro f
      have eq := sum_map_perm (List.perm_cons_erase h) f
      simp only [List.map_cons,List.sum_cons] at eq
      unfold signedWeight at *
      simp only [List.map_cons,List.sum_cons]
      have := e f
      omega
    · obtain ⟨U,V,u,v,k,e⟩ := ih N
      refine ⟨i::U,V,u.cons₂ i,v,?_,?_⟩
      · intro x hx hx'
        rcases List.mem_cons.mp hx with rfl|q
        · exact h (v.subset hx')
        · exact k _ q hx'
      · intro f
        unfold signedWeight at *
        simp only [List.map_cons,List.sum_cons]
        have := e f
        omega

private theorem weight_change (A : Counts d) (P : List (Edge d)) (j : Edge d) :
    (P.map (fun i => change A i j)).sum = sum A P j := by
  induction P with
  | nil => rfl
  | cons i l ih => simp [sum,ih]

/-- The selected positive and negative labels may be cancelled in pairs,
but the signed count contribution and the realized code are retained. -/
def CancelledRowCode (P N : List (Edge d)) (f : Conj A B) : Prop :=
  ∃ U V : List (Edge d), U.Sublist P ∧ V.Sublist N ∧ (∀ i ∈ U, i ∉ V) ∧
    (∀ f : Edge d → Int, signedWeight U V f = signedWeight P N f) ∧ RowCode U V f

def CancelledColumnCode (P N : List (Edge d)) (f : Conj A B) : Prop :=
  ∃ (g : Conj (transpose A) (transpose B)) (u v : Nat)
    (hu : Bounded (lab A) u) (hv : Bounded (lab B) v),
    CancelledRowCode P N g ∧ f = columnMap g hu hv

theorem row_protected (a : Good A) (b : Good B) (r : Rect (P ++ N))
    (eq : ∀ j, B j = A j + sum A P j - sum A N j)
    (late : ∀ i ∈ P ++ N, w ≤ i.extra) :
    ∃ f : Conj A B, CancelledRowCode P N f ∧ Protects w f := by
  obtain ⟨U,V,u,v,h,k⟩ := cancelLists_exact P N
  have sub : U ++ V ⊆ P ++ N := by
    intro i hi
    rcases List.mem_append.mp hi with z|z
    · exact List.mem_append_left _ (u.subset z)
    · exact List.mem_append_right _ (v.subset z)
  obtain ⟨f,code,hf⟩ := signed_rectangle_code a b U V
    (fun i hi j hj => r i (sub hi) j (sub hj)) h
    (by
      intro j
      have hk := k (fun i => change A i j)
      unfold signedWeight at hk
      simp only [weight_change] at hk
      have := eq j
      omega)
    (fun i hi => late i (sub hi))
  exact ⟨f,⟨U,V,u,v,h,k,code⟩,hf⟩

theorem col_after_protected (h : ∀ i ∈ L, i.dst = s)
    (e : ∀ j : Edge d, j.src = s → A j = B j)
    (r : Rect (P ++ N))
    (alg : ∀ j, transpose B j = transpose A j + sum (transpose A) P j - sum (transpose A) N j)
    (c : ∀ j, B j + sum B L j - (A j + sum A L j) = B j - A j)
    (a : Good (fun k => A k + sum A L k)) (b : Good (fun k => B k + sum B L k))
    (fa : FiniteTable (fun k => A k + sum A L k))
    (fb : FiniteTable (fun k => B k + sum B L k))
    (late : ∀ i ∈ P ++ N, w ≤ i.extra) :
    ∃ f : Conj (fun k => A k + sum A L k) (fun k => B k + sum B L k),
      CancelledColumnCode P N f ∧ Protects w f := by
  obtain ⟨u,hu⟩ := fa
  obtain ⟨v,hv⟩ := fb
  obtain ⟨g,code,hg⟩ := row_protected (A := transpose (fun k => A k + sum A L k))
    (B := transpose (fun k => B k + sum B L k)) (fun j => a j.rev) (fun j => b j.rev) r
    (by
      intro j
      have eq : ∀ i : Edge d, i.src = s →
          transpose (sum (transpose A) P) i = transpose (sum (transpose A) N) i := by
        intro i hi
        have hz := alg i.rev
        change B i = A i + sum (transpose A) P i.rev - sum (transpose A) N i.rev at hz
        unfold transpose
        rw [← e i hi] at hz
        change sum (transpose A) P i.rev = sum (transpose A) N i.rev
        omega
      rw [trans_sum,trans_sum,mult_fixed h eq]
      have z := alg j
      have w := c j.rev
      change B j.rev = A j.rev + sum (transpose A) P j - sum (transpose A) N j at z
      change B j.rev + sum B L j.rev = A j.rev + sum A L j.rev + _ - _
      omega
    ) late
  exact ⟨_,⟨g,u,v,hu,hv,code,rfl⟩,columnMap_protects g hu hv hg⟩

theorem row_after_protected (h : ∀ i ∈ L, i.src ≠ s ∧ i.dst = s)
    (r : Rect (P ++ N))
    (hs : ∀ i ∈ P ++ N, i.src ≠ s)
    (alg : ∀ j, B j = A j + sum A P j - sum A N j)
    (c : ∀ j, B j + sum B L j - (A j + sum A L j) = B j - A j)
    (a : Good (fun k => A k + sum A L k)) (b : Good (fun k => B k + sum B L k))
    (late : ∀ i ∈ P ++ N, w ≤ i.extra) :
    ∃ f : Conj (fun k => A k + sum A L k) (fun k => B k + sum B L k),
      CancelledRowCode (P ++ times N L) (N ++ times P L) f ∧ Protects w f := by
  have mem {i : Edge d} (hi : i ∈ (P ++ times N L) ++ (N ++ times P L)) :
      i ∈ P ++ N ∨ (∃ x ∈ P ++ N, i.src = x.src ∧ i.dst = s) := by
    simp only [List.mem_append] at hi
    rcases hi with (h1|h1)|(h1|h1)
    · exact .inl (List.mem_append_left _ h1)
    · obtain ⟨x,hx,z,hz,_,rfl⟩ := memTimes h1
      exact .inr ⟨x,List.mem_append_right _ hx,rfl,(h z hz).2⟩
    · exact .inl (List.mem_append_right _ h1)
    · obtain ⟨x,hx,z,hz,_,rfl⟩ := memTimes h1
      exact .inr ⟨x,List.mem_append_left _ hx,rfl,(h z hz).2⟩
  apply row_protected a b (P := P ++ times N L) (N := N ++ times P L)
  · intro i hi j hj
    have u : ∃ x ∈ P ++ N, i.src = x.src := by
      rcases mem hi with y|⟨x,hx,k,_⟩
      · exact ⟨i,y,rfl⟩
      · exact ⟨x,hx,k⟩
    obtain ⟨x,hx,k⟩ := u
    rw [k]
    rcases mem hj with y|⟨_,_,_,e⟩
    · exact r x hx j y
    · rw [e]; exact hs x hx
  · intro j
    rw [sum_append,sum_append,sum_same h,sum_same h,sum_after,sum_after]
    have := c j
    have := alg j
    omega
  · intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (h1|h1)|(h1|h1)
    · exact late i (List.mem_append_left _ h1)
    · obtain ⟨x,hx,z,_,_,rfl⟩ := memTimes h1
      have := late x (List.mem_append_right _ hx)
      unfold cat; dsimp; omega
    · exact late i (List.mem_append_right _ h1)
    · obtain ⟨x,hx,z,_,_,rfl⟩ := memTimes h1
      have := late x (List.mem_append_left _ hx)
      unfold cat; dsimp; omega

/-- All signed moves are long, before the supply program is chosen. -/
inductive LongStep (w : Nat) (s : Fin d) : Counts d → Counts d → Type
  | left {X Y} (P N : List (Edge d)) (rect : Rect (P ++ N))
      (hs : ∀ i ∈ P ++ N, i.src ≠ s)
      (alg : ∀ j, Y j = X j + sum X P j - sum X N j)
      (late : ∀ i ∈ P ++ N, w ≤ i.extra) : LongStep w s X Y
  | right {X Y} (P N : List (Edge d)) (rect : Rect (P ++ N))
      (hs : ∀ j : Edge d, j.src = s → X j = Y j)
      (alg : ∀ j, transpose Y j =
        transpose X j + sum (transpose X) P j - sum (transpose X) N j)
      (late : ∀ i ∈ P ++ N, w ≤ i.extra) : LongStep w s X Y

theorem LongStep.forget (h : LongStep w s X Y) : Step s X Y := by
  cases h with
  | left P N r hs alg _ => exact .left P N r hs alg
  | right P N r hs alg _ => exact .right P N r hs alg

/-- The code realizes the expansion lists obtained from the supplied move. -/
def LongStep.Code (p : LongStep w s X Y) (F : Family) (e : Fin d → Nat) (q : Nat)
    (g : Conj (F.prepared s e q X) (F.prepared s e q Y)) : Prop :=
  let L := F.program s e q (List.finRange d)
  match p with
  | .left P N _ _ _ _ => CancelledRowCode (P ++ times N L) (N ++ times P L) g
  | .right P N _ _ _ _ => CancelledColumnCode P N g

theorem LongStep.transport (h : LongStep w s X Y) (f : Poly X) {q : Nat}
    (a : Good (F.prepared s e q X)) (b : Good (F.prepared s e q Y)) :
    ∃ g : Conj (F.prepared s e q X) (F.prepared s e q Y), h.Code F e q g ∧ Protects w g := by
  let L := F.program s e q (List.finRange d)
  have k : ∀ i ∈ L, i.src ≠ s ∧ i.dst = s :=
    fun _ hi => ⟨(F.member s e q hi).1,(F.member s e q hi).2.1⟩
  have c := F.cancel s e q (A := Y) (B := X) (fun j hj => (h.forget.same j hj).symm)
  have fy := h.forget.poly f
  cases h with
  | left P N r hs alg late => exact row_after_protected k r hs alg c a b late
  | right P N r hs alg late =>
    exact col_after_protected (L := L) (fun i hi => (k i hi).2) hs r alg c a b
      (prepared_poly f F s e q).finite (prepared_poly fy F s e q).finite late

/-- A buffered signed route with all its moves long. -/
inductive LongRoute (F : Family) (w : Nat) (s : Fin d) (e : Fin d → Nat) :
    Counts d → Counts d → Type
  | done {X} (hx : Buffered F s e X) : LongRoute F w s e X X
  | step {X Y Z} (hx : Buffered F s e X) (p : LongStep w s X Y)
      (k : LongRoute F w s e Y Z) : LongRoute F w s e X Z

/-- Exact composite of the transported signed steps. -/
def LongRoute.Code {X Z : Counts d} (r : LongRoute F w s e X Z) (q : Nat)
    (g : Conj (F.prepared s e q X) (F.prepared s e q Z)) : Prop :=
  match r with
  | .done _ => g = TilingIso.ident _
  | .step _ p k => ∃ j l, p.Code F e q j ∧ k.Code q l ∧ g = j.thenIso l

/-- Every sufficiently late common supply stop gives a positive realization
which protects all short labels in the prepared graph. -/
theorem LongRoute.transport (h : LongRoute F w s e X Z) (f : Poly X) :
    ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q X) ∧
      ∃ g : Conj (F.prepared s e q X) (F.prepared s e q Z), h.Code q g ∧ Protects w g := by
  induction h with
  | done hx =>
    obtain ⟨n,u⟩ := hx.absorb f
    exact ⟨n,fun q hq => ⟨u q hq,_,rfl,Protects.ident _⟩⟩
  | step hx p _ ih =>
    obtain ⟨n,u⟩ := hx.absorb f
    obtain ⟨m,v⟩ := ih (p.forget.poly f)
    refine ⟨n+m, fun q hq => ?_⟩
    have a := u q (by omega)
    obtain ⟨b,g,cg,hg⟩ := v q (by omega)
    obtain ⟨j,cj,hj⟩ := p.transport f a b
    exact ⟨a,_,⟨j,g,cj,cg,rfl⟩,hj.comp hg⟩

/-- The closed code is the composite of the supplier preparation,
the transported route, and the inverse preparation. -/
theorem LongRoute.periodic_loop_code (h : LongRoute F w s e X X)
    (f : FiniteTable X) (ready : F.Ready s e X) :
    ∃ (q : Nat) (prep : Conj X (F.prepared s e q X))
      (U : List (Edge d)) (g : Conj (F.prepared s e q X) (F.prepared s e q X))
      (final : Conj X X),
      U.Perm (F.program s e q (List.finRange d)) ∧ ExpansionCode U prep ∧
      h.Code q g ∧ Protects w g ∧ final = (prep.thenIso g).thenIso prep.flip ∧
      (∀ p V, Tiled (lab X) V → PeriodicStarts p V → 0 < p → p ≤ w → final.act V = V) ∧
      (∀ V, Tiled (lab X) V → ShortOnly w V →
        UsesOnly (fun i => i.src = s ∨ i.dst ≠ s) V → final.act V = V) := by
  obtain ⟨q,u⟩ := h.transport (poly_of_good ready.good f)
  obtain ⟨good,g,cg,hg⟩ := u q (Nat.le_refl _)
  obtain ⟨prep,U,perm,cp,_⟩ := schedule_protected (w := 0) (A := X)
    ready.good good (F.program s e q (List.finRange d))
    (by intro i hi j hj; rw [(F.member _ _ _ hj).2.1]; exact (F.member _ _ _ hi).1)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  refine ⟨q,prep,U,g,_,perm,cp,cg,hg,rfl,
    fun _ _ t r pos le => hg.fixes_after_preparation prep t r pos le, ?_⟩
  intro V t short avoids
  have disjoint (i) (hi : i ∈ U) : ¬ (i.src = s ∨ i.dst ≠ s) := by
    have mem := F.member s e q ((perm.mem_iff).mp hi)
    exact fun h => h.elim mem.1 (fun n => n mem.2.1)
  exact hg.fixes_after_preparation_of_short prep t ((cp.avoids disjoint avoids).short short)

/-- With common supply preparation, a closed route gives a time-one
automorphism fixing all points of positive period at most `w`. -/
theorem LongRoute.periodic_loop (h : LongRoute F w s e X X)
    (f : FiniteTable X) (ready : F.Ready s e X) :
    ∃ g : Conj X X, ∀ p U, Tiled (lab X) U → PeriodicStarts p U →
      0 < p → p ≤ w → g.act U = U := by
  obtain ⟨_,_,_,_,g,_,_,_,_,_,fix,_⟩ := h.periodic_loop_code f ready
  exact ⟨g,fix⟩

end SFTDimension.Rectangle.Positive
