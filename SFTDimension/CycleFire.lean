import SFTDimension.LoopDecision

/-! A legal firing order for an arbitrary finite production graph, applied
to exact elementary products at a permutation sink. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce

variable {I : Type} {E : I → I → Prop}

/-- In a nonempty finite directed graph with no sources, repeatedly
discard sinks. The remaining set is predecessor closed and has no sinks. -/
private theorem core (s : List I) (J : I → Prop)
    (fin : ∀ i, J i → i ∈ s) (ne : ∃ i, J i)
    (inward : ∀ i, J i → ∃ j, J j ∧ E j i) :
    ∃ C : I → Prop, (∃ i, C i) ∧ (∀ i, C i → J i) ∧
      (∀ i, C i → ∃ j, C j ∧ E i j) ∧ (∀ i j, J i → C j → E i j → C i) := by
  classical
  by_cases ok : ∀ i, J i → ∃ j, J j ∧ E i j
  · exact ⟨J,ne,fun _ h => h,ok,fun _ _ h _ _ => h⟩
  apply Classical.byContradiction
  intro no
  apply ok
  intro i hi
  apply Classical.byContradiction
  intro sink
  have stay (j : I) (a : J j) (b : E i j) : False := sink ⟨j,a,b⟩
  have different (j k : I) (a : J k) (b : E j k) : j ≠ i := by
    rintro rfl
    exact stay k a b
  obtain ⟨u,hu,eu⟩ := inward i hi
  have small : (s.erase i).length < s.length := by
    rw [List.length_erase_of_mem (fin i hi)]
    have := List.length_pos_of_mem (fin i hi)
    omega
  obtain ⟨C,c,d,f,g⟩ := core (s.erase i) (fun j => J j ∧ j ≠ i)
    (fun j h => (List.mem_erase_of_ne h.2).mpr (fin j h.1))
    ⟨u,hu,different u i hi eu⟩ (fun j h => by
      obtain ⟨k,hk,ek⟩ := inward j h.1
      exact ⟨k,⟨hk,different k j h.1 ek⟩,ek⟩)
  exact no ⟨C,c,fun j h => (d j h).1,f,
    fun j k hj ck e => g j k ⟨hj,different j k (d k ck).1 e⟩ ck e⟩
termination_by s.length

variable {d e : Nat} {P : Mat d d} {L H : Mat e e} {X Y F : Mat d e}

def K (P : Mat d d) (L : Mat e e) (V : Mat d e) := (P.thenM V).thenM L
def atPos (V : Mat d e) (i : IJ d e) := mult V i.1 i.2
def link (P : Mat d d) (L : Mat e e) (i j : IJ d e) :=
  0 < mult P j.1 i.1 ∧ 0 < mult L i.2 j.2

theorem pos {i : IJ d e} :
    0 < atPos (K P L F) i ↔ ∃ j, 0 < atPos F j ∧ link P L j i := by
  constructor
  · intro h
    obtain ⟨v,a,b⟩ := split_pos h
    obtain ⟨u,c,t⟩ := split_pos a
    exact ⟨(u,v),t,c,b⟩
  · rintro ⟨⟨u,v⟩,a,b,c⟩
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.mul_pos b a)
      (term_le P F i.1 u v)) c) (term_le (P.thenM F) L i.1 v i.2)

theorem read (X Y : Mat d e) (i : IJ d e) :
    atPos (plus X Y) i = atPos X i + atPos Y i := by
  apply Int.natCast_inj.mp
  unfold atPos
  rw [Int.natCast_add,mult_cast,mult_cast,mult_cast]
  rfl

theorem K_add (P : Mat d d) (L : Mat e e) (X Y : Mat d e) :
    K P L (plus X Y) = plus (K P L X) (K P L Y) := by
  apply Mat.ext
  funext x j
  exact L.add (X (P x)) (Y (P x)) j

/-- A nonempty set of required cells which retains a token on every
internal firing must be marked or receive a required external firing. -/
def Safe (P : Mat d d) (L : Mat e e) (X F : Mat d e) : Prop :=
  ∀ C : IJ d e → Prop, (∃ i, C i) → (∀ i, C i → 0 < atPos F i) →
    (∀ i, C i → ∃ j, C j ∧ link P L i j) →
    (∀ i j, 0 < atPos F i → C j → link P L i j → C i) →
    ∃ i, C i ∧ 0 < atPos X i

theorem survives {C V U : Mat d e} (a : Safe P L (plus C V) (plus V U)) :
    Safe P L (plus C (K P L V)) U := by
  intro J ne live out pred
  by_cases hit : ∃ i, J i ∧ 0 < atPos (K P L V) i
  · obtain ⟨i,u,v⟩ := hit
    exact ⟨i,u,by rw [read]; omega⟩
  have none (i j) (hj : J j) (g : link P L i j) : atPos V i = 0 :=
    Nat.eq_zero_of_not_pos fun p => hit ⟨j,hj,pos.mpr ⟨i,p,g⟩⟩
  obtain ⟨i,hi,x⟩ := a J ne (fun i z => by rw [read]; have := live i z; omega)
    out (fun i j p hj g => pred i j (by rw [read,none i j hj g] at p; omega) hj g)
  obtain ⟨j,hj,g⟩ := out i hi
  rw [read,none i j hj g] at x
  exact ⟨i,hi,by rw [read]; omega⟩

private theorem enabled (a : Safe P L X F)
    (b : plus Y F = plus X (K P L F)) (ne : ∃ i, 0 < atPos F i) :
    ∃ i, 0 < atPos F i ∧ 0 < atPos X i := by
  apply Classical.byContradiction
  intro no
  have inward (i) (p : 0 < atPos F i) : ∃ j, 0 < atPos F j ∧ link P L j i := by
    apply pos.mp
    have e := congrArg (fun Z => atPos Z i) b
    simp only [read] at e
    have z := Nat.eq_zero_of_not_pos fun q => no ⟨i,p,q⟩
    omega
  obtain ⟨J,u,v,w,z⟩ := core (indices d e) _ (fun i _ => mem_indices i) ne inward
  obtain ⟨i,h,p⟩ := a J u v w z
  exact no ⟨i,v i h,p⟩

private theorem smaller {U V : Mat d e} (s : List (IJ d e))
    (p : ∃ i ∈ s, 0 < atPos V i) :
    (s.map (atPos U)).sum < (s.map (atPos (plus V U))).sum := by
  have eq : (s.map (atPos (plus V U))).sum = (s.map (atPos U)).sum + (s.map (atPos V)).sum := by
    clear p
    induction s with
    | nil => simp
    | cons i s ih => simp only [List.map_cons,List.sum_cons,read,ih]; omega
  have positive : 0 < (s.map (atPos V)).sum := by
    clear eq
    induction s with
    | nil => simp at p
    | cons j s ih =>
      obtain ⟨i,m,h⟩ := p
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp m with rfl|u
      · omega
      · have := ih ⟨i,u,h⟩
        omega
  omega

theorem fire {X F : Mat d e} (inv : L.thenM H = Mat.id e) (a : Safe P L X F)
    (b : plus Y F = plus X (K P L F)) :
    Product (upper P X H) (upper P Y H) (upper (Mat.id d) (F.thenM L) (Mat.id e)) := by
  by_cases ne : ∃ i, 0 < atPos F i
  · obtain ⟨t,f,x⟩ := enabled a b ne
    let V := Signed.matrix fun i j => min (mult X i j) (mult F i j)
    let C := Signed.matrix fun i j => mult X i j - mult F i j
    let U := Signed.matrix fun i j => mult F i j - mult X i j
    have fu : F = plus V U := by
      apply AllSFT.by_mult
      intro i j
      change _ = atPos _ (i,j)
      rw [read]
      simp only [atPos,V,U,Signed.mult_matrix]
      omega
    have cx : X = plus C V := by
      apply AllSFT.by_mult
      intro i j
      change _ = atPos _ (i,j)
      rw [read]
      simp only [atPos,V,C,Signed.mult_matrix]
      omega
    have lt : ((indices d e).map (atPos U)).sum < ((indices d e).map (atPos F)).sum := by
      rw [fu]
      apply smaller
      refine ⟨t,mem_indices _,?_⟩
      simp only [atPos,V,Signed.mult_matrix] at f x ⊢
      omega
    have v : Product (upper P X H) (upper P (plus C (K P L V)) H)
        (upper (Mat.id d) (V.thenM L) (Mat.id e)) := by
      apply Product.edge
      apply elementary_of_factors _ (upper P C H)
      · rw [Bridge.product]
        have e : (V.thenM L).thenM H = V := by
          change V.thenM (L.thenM H) = _
          rw [inv]; rfl
        rw [e,cx]; rfl
      · rw [Bridge.product,commute_plus C]; rfl
    rw [fu,cx] at a b
    rw [K_add] at b
    have z : plus Y U = plus (plus C (K P L V)) (K P L U) := by
      apply AllSFT.by_mult
      intro i j
      have g := congrArg (fun M => atPos M (i,j)) b
      change atPos _ (i,j) = atPos _ (i,j)
      simp only [read] at g ⊢
      omega
    have t' := v.append (fire inv (survives a) z)
    rw [Bridge.product] at t'
    have join : plus (U.thenM L) (V.thenM L) = F.thenM L := by
      rw [fu,commute_plus]
      apply Mat.ext
      funext y j
      exact (L.add (V y) (U y) j).symm
    simp only [times_id,id_times,join] at t'
    exact t'
  · have z : F = zero d e := AllSFT.by_mult fun i j =>
      Nat.eq_zero_of_not_pos fun p => ne ⟨(i,j),p⟩
    rw [z,K,times_zero,zero_times,zero_right,zero_right] at b
    rw [z,b,zero_times]
    apply Product.edge
    apply elementary_of_factors _ (upper P X H) <;> simp [Bridge.product]
termination_by ((indices d e).map (atPos F)).sum
decreasing_by exact lt

#print axioms fire
end SFTDimension.CycleFire
