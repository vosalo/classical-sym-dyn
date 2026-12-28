import SFTDimension.CongruenceFieldCorrection

/-! The high correction is supported on only two specified coordinates,
even when the congruence quotient and its cyclic layer argument use a
much larger ambient rank. -/
namespace SFTDimension.SupportedLayerCorrection
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds
open LayerSymbol.Poly LoopTracking LoopShortening
open IntegralRounding (magnitude sum sum_zero sum_pick)
open LayerSymbol LayerSymbol.Laws
open CongruenceLayerCorrection (equal_splits diagFactor diag_cut_class alphabetWord alphabet_full alphabet_length word_cut_prefix readW_reverse)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d l : Nat} {r : {x : K // 0≤x}}
def PairAtom (l : Nat) (i j : Fin d) (u : AnalyticMatrix.Unit K d r) : Prop :=
  ∃ (a b : Fin d) (ne : a≠b) (k : Nat), l≤k ∧
    (a=i ∧ b=j ∨ a=j ∧ b=i) ∧ ∃ s : Bool, u=atomUnit a b ne k s

theorem PairAtom.forget {i j : Fin d} {u : AnalyticMatrix.Unit K d r} (h : PairAtom l i j u) :
    SignedAtom l u := by
  obtain ⟨a,b,ne,k,late,_,s,eq⟩ := h
  exact ⟨a,b,ne,k,late,s,eq⟩

theorem PairAtom.inverse {i j : Fin d} {u : AnalyticMatrix.Unit K d r} (h : PairAtom l i j u) :
    PairAtom l i j u⁻¹ := by
  obtain ⟨a,b,ne,k,late,ij,s,rfl⟩ := h
  refine ⟨a,b,ne,k,late,ij,!s,?_⟩
  apply AnalyticMatrix.Unit.ext
  change shear a b (fun n => -atom k s n) = shear a b (atom k (!s))
  have eq : (fun n => -atom (K:=K) k s n) = atom k (!s) := by
    funext n; unfold atom; split <;> cases s <;> grind
  rw [eq]

theorem atom_pair_walk (i j a b : Fin d) (ne : a≠b) (ij : a=i ∧ b=j ∨ a=j ∧ b=i)
    {x y : Nat → K} {N : Nat} {δ : K}
    (dp : 0<δ) (q : Cheap l r.val δ x) (p : AtomPath x l N y) :
    ∀ B : RootBound r y, Walk (PairAtom l i j) (SymBall δ 1) 1 (rootUnit a b ne y B) := by
  induction p with
  | start =>
    intro B
    rw [root_zero]
    exact .stay ((control (r:=r) (d:=d) δ dp).mono (by omega) (control δ dp).one)
  | @step y py k lo hi negative dom ih =>
    intro B
    have dp' : 0≤δ := by grind
    let byy : RootBound r y := ⟨δ,dp',AtomPath.mass_bound py q⟩
    let u : AnalyticMatrix.Unit K d r := rootUnit a b ne y byy
    have path : Walk (PairAtom l i j) (SymBall δ 1) 1 u := ih byy
    have eq : u * atomUnit a b ne k negative = rootUnit a b ne (fun n => y n+atom k negative n) B :=
      root_sum a b ne y _ byy (atom_bound k negative) B
    rw [←eq]
    refine path.trans (.move path.end_ok ⟨a,b,ne,k,lo,ij,negative,rfl⟩ ?_)
    rw [eq]
    exact root_ball a b ne _ B dp' (fun n =>
      IsPreorder.le_trans _ _ _ (mass_dominated r.property dom n) (q.2.2 n))

theorem pair_cut_walk {δ : K} (i j : Fin d) (dp : 0<δ)
    (x : Alphabet K d l r δ × Bool) (N : Nat)
    (ij : x.1.factor.target=i ∧ x.1.factor.source=j ∨ x.1.factor.target=j ∧ x.1.factor.source=i) :
    Walk (PairAtom l i j) (SymBall δ 1) 1 (letter (cutRoot N) x) := by
  obtain ⟨x,sign⟩ := x
  cases sign
  · have t := finite_cut_cheap x.cheap N
    have p := atomize (N:=N) t.1 t.2.1 (fun k hk => if_neg (by omega))
    change Walk (PairAtom l i j) (SymBall δ 1) 1 (rootCut _ _ x.factor.ne x.factor.label (cheap_bound x.cheap) N)
    have e : rootCut _ _ x.factor.ne x.factor.label (cheap_bound x.cheap) N =
      rootUnit _ _ x.factor.ne (cutLabel N x.factor.label) (cheap_bound t) := AnalyticMatrix.Unit.ext rfl
    rw [e]
    exact atom_pair_walk i j _ _ x.factor.ne ij dp t p (cheap_bound t)
  · have t := (finite_cut_cheap x.cheap N).negate
    have p := atomize (N:=N) t.1 t.2.1 (fun k hk => by
      rw [cutLabel,if_neg (by omega : ¬k<N)]; grind)
    change Walk (PairAtom l i j) (SymBall δ 1) 1 ((rootCut _ _ x.factor.ne x.factor.label (cheap_bound x.cheap) N)⁻¹)
    have e : (rootCut _ _ x.factor.ne x.factor.label (cheap_bound x.cheap) N)⁻¹ =
      rootUnit _ _ x.factor.ne (fun n=> -cutLabel N x.factor.label n) (cheap_bound t) := AnalyticMatrix.Unit.ext rfl
    rw [e]
    exact atom_pair_walk i j _ _ x.factor.ne ij dp t p (cheap_bound t)

theorem pair_split {δ : K} (i j : Fin d) (dp : 0<δ)
    (w : Word (Alphabet K d l r δ)) (N : Nat)
    (mem : ∀ x∈w,x.1.factor.target=i ∧ x.1.factor.source=j ∨ x.1.factor.target=j ∧ x.1.factor.source=i) :
    Walk (PairAtom l i j) (SymBall δ w.length) 1 (cuts cutRoot w N) := by
  let C := control (r:=r) (d:=d) δ dp
  induction w with
  | nil => exact .stay C.one
  | cons a w ih =>
    have h := pair_cut_walk i j dp a N (mem _ List.mem_cons_self)
    have t := ih (fun x hx=>mem x (List.mem_cons_of_mem _ hx))
    exact (h.weaken (fun _ x=>C.mono (by simp) x)).trans
      (show Walk (PairAtom l i j) (SymBall δ (w.length+1)) (letter (cutRoot N) a)
        (letter (cutRoot N) a * cuts cutRoot w N) from by
          have z := t.insert (C:=C) h.end_ok
          simpa only [Nat.add_comm 1 w.length] using z)

theorem alphabet_pair {δ : K} (i j : Fin d) (f : List (Factor K d))
    (h : ∀ x∈f,Cheap l r.val δ x.label)
    (ij : ∀ x∈f,x.target=i ∧ x.source=j ∨ x.target=j ∧ x.source=i) :
    ∀ x∈alphabetWord f h,x.1.factor.target=i ∧ x.1.factor.source=j ∨ x.1.factor.target=j ∧ x.1.factor.source=i := by
  induction f with
  | nil => simp [alphabetWord]
  | cons a w ih =>
    intro x hx
    simp only [alphabetWord,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ij _ List.mem_cons_self
    · exact ih _ (fun x hx=>ij x (List.mem_cons_of_mem _ hx)) x hx

theorem diag_pair (i j : Fin d) (ne : i≠j) (p q : Nat)
    (x : Factor K d) (hx : x∈diagFactor i j ne p q) :
    x.target=i ∧ x.source=j ∨ x.target=j ∧ x.source=i := by
  unfold diagFactor at hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp

theorem pair_reverse {δ : K} (i j : Fin d) (w : Word (Alphabet K d l r δ))
    (mem : ∀ x∈w,x.1.factor.target=i ∧ x.1.factor.source=j ∨ x.1.factor.target=j ∧ x.1.factor.source=i) :
    ∀ x∈rev w,x.1.factor.target=i ∧ x.1.factor.source=j ∨ x.1.factor.target=j ∧ x.1.factor.source=i := by
  intro x hx
  unfold rev at hx
  rw [List.mem_reverse] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact mem y hy
theorem pair_layer_correction (T : Triple (Fin d)) (arch : Arch K)
    {l J H : Nat} {c ε : K} (hl : 0<l) (hJ : 2*l+1≤J)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (ep : 0<ε) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      pr (J-1) false w=(roots T (J-1)).generator ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      Prefix H (OrderedWordEndpoint.readW r w).f I ∧
      Walk (PairAtom l T.a T.b) (SymBall (c+c) 8) 1 (OrderedWordEndpoint.readW r w) := by
  let p := l
  let q := J-l
  have pq : p+q=J := by dsimp [p,q]; omega
  have lp : l≤p := Nat.le_refl _
  have lq : l+1≤q := by dsimp [q]; omega
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  obtain ⟨eq,h1,h2⟩ := equal_splits (K:=K) T.a T.b T.ab lp lq hl r.property rl rc tiny
  let a := alphabetWord (diagFactor (K:=K) T.a T.b T.ab p q) h1
  let b := alphabetWord (diagFactor (K:=K) T.a T.b T.ab (p+1) (q-1)) h2
  let v := a++rev b
  have ident : read fullRoot a = read fullRoot b :=
    AnalyticMatrix.Unit.ext ((alphabet_full _ h1).trans (eq.trans (alphabet_full _ h2).symm))
  have loop : read fullRoot v=1 := by
    unfold v
    rw [read_append,read_rev,ident,right_inv]
  have conv := LoopTracking.approx (control (r:=r) (d:=d) ε ep)
    (fun x : Alphabet K d l r (c+c)=>cutRoot_limit arch x) v
  change UnitApproaches (cuts cutRoot v) (read fullRoot v) at conv
  rw [loop] at conv
  have small := (control (r:=r) (d:=d) ε ep).small conv
  have path : Late (fun N => Walk (PairAtom l T.a T.b) (SymBall (c+c) 8) 1 (cuts cutRoot v N)) := by
    have len : v.length=8 := by
      unfold v
      rw [List.length_append,rev_length]
      unfold a b
      rw [alphabet_length,alphabet_length]
      simp [diagFactor]
    refine ⟨0,fun N _=>?_⟩
    rw [←len]
    apply pair_split T.a T.b dp
    intro x hx
    rcases List.mem_append.mp hx with z|z
    · exact alphabet_pair _ _ _ h1 (diag_pair _ _ _ _ _) x z
    · exact pair_reverse _ _ b (alphabet_pair _ _ _ h2 (diag_pair _ _ _ _ _)) x z
  obtain ⟨N,hN⟩ := small.both path
  let N' := N+J+H+2
  have hn := hN N' (by dsimp [N']; omega)
  obtain ⟨u,hu,eu,ru⟩ := diag_cut_class T lp (by omega : l≤q) (by omega : 0<p+q)
    (by dsimp [N']; omega : p<N') (by dsimp [N']; omega : q<N') h1
  obtain ⟨w,hw,ew,rw'⟩ := diag_cut_class T (by omega : l≤p+1) (by omega : l≤q-1)
    (by omega : 0<p+1+(q-1)) (by dsimp [N']; omega : p+1<N')
    (by dsimp [N']; omega : q-1<N') h2
  have hq : p+1+(q-1)=J := by omega
  rw [pq] at ru
  rw [hq] at rw'
  have E : OrderedWordEndpoint.readW r (u*w⁻¹)=cuts cutRoot v N' := by
    change OrderedWordEndpoint.readW r u * OrderedWordEndpoint.readW r w⁻¹=_
    rw [readW_reverse,eu,ew]
    unfold v cuts
    rw [read_append,read_rev]
  refine ⟨u*w⁻¹,.mul hu hw.inv,?_,?_,?_,?_⟩
  · rw [pmul,pinv,ru,rw']
    have E' : power (roots T (J-1)).generator q =
        (roots T (J-1)).generator * power (roots T (J-1)).generator (q-1) := by
      conv => lhs; rw [show q=1+(q-1) by omega,power_add,power,power,LayerSymbol.Laws.one_mul]
    rw [E',LayerSymbol.Laws.assoc,right_inv,LayerSymbol.Laws.mul_one]
  · rw [E]
    exact hn.1
  · rw [E]
    have pr := word_cut_prefix (N:=N') v
    rw [loop] at pr
    exact fun i j k hk=>pr i j k (by dsimp [N']; omega)
  · rw [E]
    exact hn.2


open CongruenceFieldCorrection (prefix_action readW_power pr_power delayed_power same_power ball_relax)
theorem pair_power_correction (T : Triple (Fin d)) (arch : Arch K)
    {l J H : Nat} {c ε : K} (hl : 0<l) (hJ : 2*l+1≤J)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (ep : 0<ε) (n : Nat) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      pr (J-1) false w=power (roots T (J-1)).generator n ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      (∀ v i k, k<H → w.act v i k=v i k) ∧
      Walk (PairAtom l T.a T.b) (SymBall (c+c) 9) 1 (OrderedWordEndpoint.readW r w) := by
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  let e := if ε≤c+c then ε else c+c
  have epos : 0<e := by unfold e; split <;> grind
  have eε : e≤ε := by unfold e; split <;> grind
  have ed : e≤c+c := by unfold e; split <;> grind
  obtain ⟨η,ηp,R⟩ := smaller_radius arch epos n
  obtain ⟨w,hw,rw',sw,pw,path⟩ := pair_layer_correction (r:=r) T arch (H:=H) hl hJ rp rl rc tiny ηp
  have balls (k : Nat) : SymBall η k (power (OrderedWordEndpoint.readW r w) k) := by
    induction k with
    | zero => exact (control (r:=r) η ηp).one
    | succ k ih => exact (control (r:=r) η ηp).mul ih sw
  have R1 (x : K) : rad x 1=x := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  refine ⟨power w n,delayed_power hw n,by rw [pr_power,rw'],?_,same_power (prefix_action pw) n,?_⟩
  · rw [readW_power]
    exact ball_relax (balls n) (by rw [R1]; grind)
  · rw [readW_power]
    have go (k : Nat) (kn : k≤n) :
        Walk (PairAtom l T.a T.b) (SymBall (c+c) 9) 1 (power (OrderedWordEndpoint.readW r w) k) := by
      induction k with
      | zero => exact .stay ((control (r:=r) (d:=d) (c+c) dp).mono (by omega) (control (r:=r) (d:=d) (c+c) dp).one)
      | succ k ih =>
        have prev := ih (by omega)
        have ball : SymBall (c+c) 1 (power (OrderedWordEndpoint.readW r w) k) :=
          ball_relax (balls k) (by rw [R1]; have := rad_mono (by grind : 0≤η) (show k≤n by omega); grind)
        exact prev.trans (path.insert (C:=control (r:=r) (d:=d) (c+c) dp) ball)
    exact go n (by omega)
theorem pair_finite_correction (T : Triple (Fin d)) (arch : Arch K)
    {l m H : Nat} {c : K} (hl : 0<l) (hm : 2*l≤m+1)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^l≤c)
    (tiny : c+c≤1) (x : W (Fin d)) (low : Rel m false x 1)
    (near : ∀ v i k, k<H → x.act v i k=v i k) (s : Nat) (sH : m+s<H)
    {ε : K} (ep : 0<ε) :
    ∃ w : W (Fin d), DelaySort.Delayed l w ∧
      Rel (m+s) false x w ∧
      SymBall ε 1 (OrderedWordEndpoint.readW r w) ∧
      (∀ v i k, k<H → w.act v i k=v i k) ∧
      Walk (PairAtom l T.a T.b) (SymBall (c+c) 10) 1 (OrderedWordEndpoint.readW r w) := by
  have cp : 0<c := by have H := pos_pow rp l; grind
  have dp : 0<c+c := by grind
  let C := control (r:=r) (d:=d) (c+c) dp
  have R1 (x : K) : rad x 1=x := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  induction s generalizing ε with
  | zero =>
    refine ⟨1,.one,low,?_,fun _ _ _ _=>rfl,.stay (C.mono (by omega) C.one)⟩
    exact (control (r:=r) (d:=d) ε ep).mono (by omega) (control (r:=r) (d:=d) ε ep).one
  | succ s ih =>
    let e := if ε≤c+c then ε else c+c
    have epos : 0<e := by unfold e; split <;> grind
    have eε : e≤ε := by unfold e; split <;> grind
    have ed : e≤c+c := by unfold e; split <;> grind
    obtain ⟨η,ηp,R⟩ := smaller_radius arch epos 2
    have ηd : η≤c+c := by
      have f := rad_mono (by grind : 0≤η) (show 1≤2 by omega)
      rw [R1] at f
      grind
    obtain ⟨z,hz,hrel,zball,znear,zpath⟩ := ih (by omega) ηp
    let n := m+s+1
    have rr : Rel (n-1) false (z⁻¹*x) 1 := by
      rw [show n-1=m+s by rfl]
      exact (Rel.mul (Rel.r z⁻¹) hrel).join (.exactEq (rev_act z))
    have same : ∀ v i k, k<H → (z⁻¹*x).act v i k=v i k := by
      intro v i k hk
      rw [act_mul]
      have h := same_act z⁻¹ (n:=k) (u:=x.act v) (v:=z.act v) (fun i j hj=>by
        rw [near _ _ _ (by omega),znear _ _ _ (by omega)]) i k (by omega)
      rwa [rev_act] at h
    obtain ⟨a,ha,eq⟩ := cyclic (n:=n) T (by dsimp [n]; omega) rr
      (by intro i j; exact same _ _ _ (by dsimp [n]; omega))
    rw [pone,←inv_unique (mul_one (1:Q (Fin d) n false)),LayerSymbol.Laws.mul_one] at eq
    obtain ⟨u,hu,uc,uball,unear,upath⟩ := pair_power_correction (r:=r) T arch (l:=l)
      (J:=n+1) (H:=H) hl (by dsimp [n]; omega) rp rl rc tiny ηp a
    have uc' : pr n false u=power (roots T n).generator a := by
      simpa only [Nat.add_sub_cancel] using uc
    refine ⟨z*u,.mul hz hu,?_,?_,?_,?_⟩
    · change Rel n false x (z*u)
      apply pe.mp
      rw [pmul,uc',←eq,pmul,pinv,←LayerSymbol.Laws.assoc,LayerSymbol.Laws.right_inv,
        LayerSymbol.Laws.one_mul]
    · change SymBall ε 1 (OrderedWordEndpoint.readW r z*OrderedWordEndpoint.readW r u)
      exact ball_relax ((control (r:=r) (d:=d) η ηp).mul zball uball)
        (by rw [R1]; grind)
    · intro v i k hk
      rw [act_mul,znear _ _ _ hk,unear _ _ _ hk]
    · change Walk (PairAtom l T.a T.b) (SymBall (c+c) 10) 1
        (OrderedWordEndpoint.readW r z*OrderedWordEndpoint.readW r u)
      exact zpath.trans (upath.insert (C:=C) (ball_relax zball (by rw [R1,R1]; exact ηd)))


#print axioms pair_layer_correction
#print axioms pair_finite_correction
end SFTDimension.SupportedLayerCorrection
