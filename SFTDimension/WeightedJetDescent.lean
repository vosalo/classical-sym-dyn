import SFTDimension.WeightedNormalCertificate

/-! Exact fixed-board descent with individual source-column jets.
The trace-free last-layer coordinates are projected onto active columns.
Three zero-weight slots suffice to realize this projected layer by high
weighted monomial roots. No stable rank statement is required. -/
namespace SFTDimension.WeightedJetDescent
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpareBounds AnalyticRoots
open SeriesInverse SeriesDeterminant LayerSymbol LayerSymbol.Laws LayerSymbol.Poly
open WeightedNormalEndpoint SupportedLayerCorrection
open WeightedLayerDescent
open CongruenceLayerCorrection (readW_reverse)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a k q : Nat} {w : Fin d → Nat} {r : {x : K // 0≤x}}

def ColumnNear (a : Nat) (w : Fin d→Nat) (x : W (Fin d)) : Prop :=
  ∀ j i n, n < 2*a+w j → x.act (unit j) i n = unit j i n

theorem ColumnNear.one : ColumnNear a w (1:W (Fin d)) := by intro j i n hn; rfl

theorem ColumnNear.mul {x y : W (Fin d)} (hx : ColumnNear a w x)
    (hy : ColumnNear a w y) : ColumnNear a w (x*y) := by
  intro j i n hn
  rw [act_mul]
  have e := same_act x (n:=n) (u:=y.act (unit j)) (v:=unit j)
    (fun i m hm=>hy _ i m (by omega)) i n (by omega)
  rw [e,hx _ _ _ hn]

theorem ColumnNear.inv {x : W (Fin d)} (hx : ColumnNear a w x) :
    ColumnNear a w x⁻¹ := by
  intro j i n hn
  have e := same_act x⁻¹ (n:=n) (u:=x.act (unit j)) (v:=unit j)
    (fun i m hm=>hx _ i m (by omega)) i n (by omega)
  rw [rev_act] at e
  exact e.symm

def Patch (a k : Nat) (w : Fin d→Nat) (x : W (Fin d)) (r : {x : K // 0≤x}) : Prop :=
  Rel (k-1) false x 1 ∧ Generated a w (OrderedWordEndpoint.readW r x) ∧
  ∀ j, k < 2*a+w j → x.act (unit j) = unit j

theorem Patch.one : Patch a k w (1:W (Fin d)) r :=
  ⟨.r _,.one,fun _ _ => rfl⟩

theorem Patch.mul {x y : W (Fin d)} (hx : Patch a k w x r) (hy : Patch a k w y r) :
    Patch a k w (x*y) r :=
  ⟨(hx.1.mul hy.1).join (.exactEq fun _=>rfl),.mul hx.2.1 hy.2.1,
    fun j hj => by rw [act_mul,hy.2.2 _ hj,hx.2.2 _ hj]⟩

theorem Patch.inv {x : W (Fin d)} (hx : Patch a k w x r) : Patch a k w x⁻¹ r := by
  refine ⟨hx.1.neg,?_,?_⟩
  · rw [readW_reverse]
    exact hx.2.1.inv
  · intro j hj
    have e := rev_act x (unit j)
    rw [hx.2.2 _ hj] at e
    exact e

theorem Patch.near {x : W (Fin d)} (hx : Patch a k w x r) : ColumnNear a w x := by
  intro j i n hn
  by_cases h : k < 2*a+w j
  · rw [hx.2.2 _ h]
  · have nk : n≤k-1 := by omega
    exact agree hx.1 (unit j) i n nk

theorem root_generated {i j : Fin d} (ij : i≠j) {l : Nat}
    (h : a+w j≤l) : Generated a w (OrderedWordEndpoint.readW r (E i j l)) := by
  unfold E
  rw [OrderedWordEndpoint.readW]
  split
  · contradiction
  · exact .atom ⟨i,j,ij,l,h,false,by congr⟩

theorem root_patch {i j : Fin d} (ij : i≠j) (kp : 0<k)
    (h : 2*a+w j≤k) : Patch a k w (E i j k) r := by
  refine ⟨.high _ _ _ (by omega),root_generated ij (by omega),?_⟩
  intro l hl
  have jl : j≠l := by intro e; rw [←e] at hl; omega
  funext i' n
  simp [epos ij,Poly.unit,jl]

-- Rank-one diagonal layer, exactly as an integral polynomial word.
def col (i s t : Fin d) (a : Nat) : W (Fin d) := E i t a * E s t a
def row (i s t : Fin d) (b : Nat) : W (Fin d) := E t i b * (E t s b)⁻¹

theorem col_act {i s t : Fin d} (it : i≠t) (st : s≠t) (_is : i≠s)
    (v : V (Fin d)) (u : Fin d) (n a : Nat) :
    (col i s t a).act v u n =
      v u n + if (u=i∨u=s) ∧ a≤n then v t (n-a) else 0 := by
  simp only [col,act_mul,epos it,epos st]
  grind

theorem row_act {i s t : Fin d} (it : i≠t) (st : s≠t) (_is : i≠s)
    (v : V (Fin d)) (u : Fin d) (n b : Nat) :
    (row i s t b).act v u n =
      v u n + if u=t ∧ b≤n then v i (n-b)-v s (n-b) else 0 := by
  simp only [row,act_mul,epos it.symm,eneg st.symm]
  grind

theorem col_rev {i s t : Fin d} (it : i≠t) (st : s≠t) (_is : i≠s)
    (v : V (Fin d)) (u : Fin d) (n a : Nat) :
    (col i s t a)⁻¹.act v u n =
      v u n - if (u=i∨u=s) ∧ a≤n then v t (n-a) else 0 := by
  change ((E s t a)⁻¹*(E i t a)⁻¹).act v u n = _
  simp only [act_mul,eneg it,eneg st]
  grind

theorem row_rev {i s t : Fin d} (it : i≠t) (st : s≠t) (_is : i≠s)
    (v : V (Fin d)) (u : Fin d) (n b : Nat) :
    (row i s t b)⁻¹.act v u n =
      v u n - if u=t ∧ b≤n then v i (n-b)-v s (n-b) else 0 := by
  change (E t s b * (E t i b)⁻¹).act v u n = _
  simp only [act_mul,eneg it.symm,epos st.symm]
  grind

theorem diag_exact {i s t : Fin d} (it : i≠t) (st : s≠t) (is : i≠s)
    (a b : Nat) (v : V (Fin d)) :
    (col i s t a * row i s t b * (col i s t a)⁻¹ * (row i s t b)⁻¹).act v =
      (Y i s (a+b)).act v := by
  funext u n
  simp only [act_mul,col_act it st is,col_rev it st is,row_act it st is,row_rev it st is,
    yact is,Nat.sub_sub]
  grind

theorem diag_generated {i s t : Fin d} (it : i≠t) (st : s≠t) (is : i≠s)
    (zt : w t=0) (zs : w s=0) (h : 2*a+w i≤k) :
    Generated a w (OrderedWordEndpoint.readW r (Y i s k)) := by
  have e : OrderedWordEndpoint.readW r (col i s t a * row i s t (k-a) *
      (col i s t a)⁻¹ * (row i s t (k-a))⁻¹) = OrderedWordEndpoint.readW r (Y i s k) :=
    OrderedWordEndpoint.readW_eq_of_act (by
      have f := diag_exact it st is a (k-a)
      rw [show a+(k-a)=k by omega] at f
      exact f)
  rw [←e]
  have c : Generated a w (OrderedWordEndpoint.readW r (col i s t a)) :=
    .mul (root_generated it (by omega)) (root_generated st (by omega))
  have g : Generated a w (OrderedWordEndpoint.readW r (row i s t (k-a))) := by
    change Generated a w (OrderedWordEndpoint.readW r (E t i (k-a)) *
      OrderedWordEndpoint.readW r (E t s (k-a))⁻¹)
    rw [readW_reverse]
    exact .mul (root_generated it.symm (by omega)) ((root_generated st.symm (by omega)).inv)
  change Generated a w (OrderedWordEndpoint.readW r (col i s t a) *
    OrderedWordEndpoint.readW r (row i s t (k-a)) *
    OrderedWordEndpoint.readW r (col i s t a)⁻¹ *
    OrderedWordEndpoint.readW r (row i s t (k-a))⁻¹)
  rw [readW_reverse,readW_reverse]
  exact .mul (.mul (.mul c g) c.inv) g.inv

theorem diag_patch {i s t : Fin d} (it : i≠t) (st : s≠t) (is : i≠s)
    (zt : w t=0) (zs : w s=0) (kp : 0<k) (h : 2*a+w i≤k) :
    Patch a k w (Y i s k) r := by
  refine ⟨?_,diag_generated it st is zt zs h,?_⟩
  · exact (((Rel.r (E i s 0)).mul (.high s i k (by omega))).mul (.r _)).join
      (.exactEq fun v => by rw [act_mul,act_mul,act_one,act_rev,act_one])
  · intro j hj
    have ij : i≠j := by intro e; rw [←e] at hj; omega
    have sj : s≠j := by intro e; rw [←e] at hj; omega
    funext l n
    simp [yact is,Poly.unit,ij,sj]



open Kernel

theorem pick_spare (T : Triple (Fin d)) (zb : w T.b=0) (zc : w T.c=0)
    {i : Fin d} (_is : i≠T.a) : ∃ t, i≠t ∧ T.a≠t ∧ w t=0 := by
  by_cases e : i=T.b
  · exact ⟨T.c,by rw [e]; exact T.bc,T.ac,zc⟩
  · exact ⟨T.b,e,T.ab,zb⟩

theorem basis_patch (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (zc : w T.c=0) (kp : 0<k) (u : Slot (F T.a k).o)
    (h : 2*a+w u.val.2≤k) :
    ∃ x : W (Fin d), Patch a k w x r ∧ pr k true x=(F T.a k).basis u := by
  obtain ⟨⟨i,j⟩,hne⟩ := u
  by_cases e : i=j
  · subst j
    have is : i≠T.a := by intro e; exact hne (by simp [e,F])
    obtain ⟨t,it,st,zt⟩ := pick_spare T zb zc is
    exact ⟨Y i T.a k,diag_patch it st is zt za kp h,by simp [Family.basis,F]⟩
  · exact ⟨E i j k,root_patch e kp h,by simp [Family.basis,F,e]⟩

theorem span_of_low (T : Triple (Fin d)) (kp : 0<k) {x : W (Fin d)}
    (low : Rel (k-1) false x 1) : (F T.a k).S (pr k true x) := by
  have z := lastD T.a kp low
  rw [pone,←inv_unique (Laws.mul_one (1:Q (Fin d) k true)),Laws.mul_one] at z
  exact last_span (rels T.a kp (spares T)) z

-- Taking a projection onto active source columns gives an exact
-- weighted patch for any formal expression in the additive layer.
theorem projected_patch (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (zc : w T.c=0) (kp : 0<k)
    {g : Q (Fin d) k true} (hg : (F T.a k).S g) :
    ∃ x : W (Fin d), Patch a k w x r ∧ ∀ u : Slot (F T.a k).o,
      Family.Relations.read (F T.a k) (pr k true x) u =
        if 2*a+w u.val.2≤k then Family.Relations.read (F T.a k) g u else 0 := by
  let D := rels T.a kp (spares T)
  have read_one (u : Slot (F T.a k).o) : Family.Relations.read (F T.a k) 1 u=0 := by
    have e := D.read_add 1 1 .one .one u
    rw [Laws.one_mul] at e
    omega
  have read_inv {g : Q (Fin d) k true} (hg : (F T.a k).S g) (u : Slot (F T.a k).o) :
      Family.Relations.read (F T.a k) g⁻¹ u = -Family.Relations.read (F T.a k) g u := by
    have e := D.read_add g⁻¹ g (.inv hg) hg u
    rw [left_inv,read_one] at e
    omega
  induction hg with
  | one => exact ⟨1,Patch.one,fun u => by simp only [pone,read_one,ite_self]⟩
  | gen u =>
    by_cases h : 2*a+w u.val.2≤k
    · obtain ⟨x,p,eq⟩ := basis_patch (r:=r) T za zb zc kp u h
      refine ⟨x,p,fun v=>?_⟩
      rw [eq,D.read_delta]
      by_cases vh : 2*a+w v.val.2≤k
      · rw [if_pos vh]
      · rw [if_neg vh,if_neg (show u≠v by intro e; rw [←e] at vh; exact vh h)]
    · refine ⟨1,Patch.one,fun v=>?_⟩
      rw [pone,read_one,D.read_delta]
      by_cases vh : 2*a+w v.val.2≤k
      · rw [if_pos vh,if_neg (show u≠v by intro e; rw [e] at h; exact h vh)]
      · rw [if_neg vh]
  | @mul g f hg hf ihg ihf =>
    obtain ⟨x,hx,rx⟩ := ihg
    obtain ⟨y,hy,ry⟩ := ihf
    refine ⟨x*y,hx.mul hy,fun u=>?_⟩
    rw [pmul,D.read_add _ _ (span_of_low T kp hx.1) (span_of_low T kp hy.1),
      rx,ry,D.read_add _ _ hg hf]
    split <;> simp
  | @inv g hg ih =>
    obtain ⟨x,hx,rx⟩ := ih
    refine ⟨x⁻¹,hx.inv,fun u=>?_⟩
    rw [pinv,read_inv (span_of_low T kp hx.1),rx,read_inv hg]
    split <;> simp

theorem inactive_read (T : Triple (Fin d)) (za : w T.a=0) (ak : 2*a≤k)
    {x : W (Fin d)} (near : ColumnNear a w x)
    (u : Slot (F T.a k).o) (h : k<2*a+w u.val.2) :
    Family.Relations.read (F T.a k) (pr k true x) u=0 := by
  obtain ⟨⟨i,j⟩,e⟩ := u
  change k<2*a+w j at h
  have js : j≠T.a := by intro e; rw [e,za] at h; omega
  have e1 : cf (pr k true x) i j=0 := Int.sub_eq_zero.mpr (near j i k h)
  have e2 : cf (pr k true x) j j=0 := Int.sub_eq_zero.mpr (near j j k h)
  change dual (cf (pr k true x)) _=0
  unfold dual
  dsimp only
  have js' : j≠(F T.a k).o := js
  split
  · rename_i h; rw [h,e2]
  · rw [e1,e2]; split <;> simp

theorem active_patch (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (zc : w T.c=0) (kp : 0<k) (ak : 2*a≤k)
    {x : W (Fin d)} (low : Rel (k-1) false x 1)
    (near : ColumnNear a w x) :
    ∃ p : W (Fin d), Patch a k w p r ∧ Rel k true x p := by
  let D := rels T.a kp (spares T)
  have hx := span_of_low T kp low
  obtain ⟨p,hp,rp⟩ := projected_patch (r:=r) (a:=a) T za zb zc kp hx
  have hps := span_of_low T kp hp.1
  have eq : ∀ u, Family.Relations.read (F T.a k) (pr k true x) u =
      Family.Relations.read (F T.a k) (pr k true p) u := by
    intro u
    rw [rp]
    split
    · rfl
    · exact inactive_read T za ak near u (by omega)
  have e : pr k true x * (pr k true p)⁻¹=1 := by
    apply faithful (Family.Relations.read (F T.a k)) D.basisComm D.read_add D.read_delta
      (.mul hx (.inv hps))
    intro u
    have e1 := D.read_add (pr k true x) (pr k true p)⁻¹ hx (.inv hps) u
    have e2 := D.read_add (pr k true p) (pr k true p)⁻¹ hps (.inv hps) u
    have e3 := D.read_add 1 1 .one .one u
    rw [Laws.one_mul] at e3
    rw [right_inv] at e2
    rw [eq] at e1
    omega
  refine ⟨p,hp,pe.mp ?_⟩
  apply cancel (c:=(pr k true p)⁻¹)
  rw [e,right_inv]



/-- Advance by one ordinary relative class. The matrix part of this
layer is generated by active-column patches, and the remaining cyclic
part has an arbitrarily high ordinary identity jet. -/
theorem raise (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (zc : w T.c=0) (arch : Arch K) {c : K} (ha : 0<a)
    (ak : 2*a≤k) (qw : ∀ j, a+w j≤q)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    {x : W (Fin d)} (low : Rel (k-1) false x 1) (near : ColumnNear a w x) :
    ∃ z y : W (Fin d), Rel k false z 1 ∧ ColumnNear a w z ∧
      Generated a w (OrderedWordEndpoint.readW r y) ∧
      OrderedWordEndpoint.readW r x = OrderedWordEndpoint.readW r z * OrderedWordEndpoint.readW r y := by
  obtain ⟨p,hp,ep⟩ := active_patch (r:=r) T za zb zc (by omega) ak low near
  obtain ⟨b,eb⟩ := collect_swaps T ep
  obtain ⟨u,_,uc,_,unear,path⟩ := pair_power_correction (r:=r) T arch (l:=a)
    (J:=k+1) (H:=2*q) ha (by omega) rp rl rc tiny (ε:=1)
    (OrderedRing.zero_lt_one (R:=K)) b
  have uc' : pr k false u=power (roots T k).generator b := by
    simpa only [Nat.add_sub_cancel] using uc
  have un : ColumnNear a w u := by
    intro j i n hn
    exact unear _ _ _ (by have := qw j; omega)
  let y := u*p
  let z := x*y⁻¹
  have eq : Rel k false x y := pe.mp (by dsimp only [y]; rw [pmul,uc',eb])
  have zlow : Rel k false z 1 :=
    (eq.mul (.r y⁻¹)).join (.exactEq (act_rev y))
  have gy : Generated a w (OrderedWordEndpoint.readW r y) :=
    .mul (pair_walk_generated za zb path .one) hp.2.1
  refine ⟨z,y,zlow,near.mul (un.mul hp.near).inv,gy,?_⟩
  change OrderedWordEndpoint.readW r x = OrderedWordEndpoint.readW r (z*y)
  apply OrderedWordEndpoint.readW_eq_of_act
  intro v
  change x.act v = (z*y).act v
  simp only [z,act_mul,rev_act]

/-- Fixed actual rank; input is any elementary word with its coarse
ordinary relative class zero and the original source-specific high
jets. The three common spare positions carry zero weight. -/
theorem generated (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (zc : w T.c=0) (arch : Arch K) {c : K} (ha : 0<a)
    (qw : ∀ j, a+w j≤q)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    (x : W (Fin d)) (low : Rel (2*a-1) false x 1) (near : ColumnNear a w x) :
    Generated a w (OrderedWordEndpoint.readW r x) := by
  have aq : a≤q := by have := qw T.a; omega
  have go (s : Nat) (hs : 2*a+s≤2*q) (x : W (Fin d))
      (lo : Rel (2*q-s-1) false x 1) (ne : ColumnNear a w x) :
      Generated a w (OrderedWordEndpoint.readW r x) := by
    induction s generalizing x with
    | zero =>
      have lo' : Rel (DelaySort.top q) false x 1 := by
        simpa only [DelaySort.top,Nat.sub_zero] using lo
      obtain ⟨v,hv,eq⟩ := DelaySort.Exact.rel_late T lo'
      have e : OrderedWordEndpoint.readW r x=OrderedWordEndpoint.readW r v :=
        OrderedWordEndpoint.readW_eq_of_act (by intro u; simpa only [act_mul,act_one] using eq u)
      rw [e]
      exact delayed_generated qw hv
    | succ s ih =>
      let k := 2*q-(s+1)
      have lo' : Rel (k-1) false x 1 := lo
      have ak : 2*a≤k := by dsimp [k]; omega
      obtain ⟨z,y,lz,nz,gy,e⟩ := raise T za zb zc arch ha ak qw rp rl rc tiny lo' ne
      have lz' : Rel (2*q-s-1) false z 1 := by rw [show 2*q-s-1=k by dsimp [k]; omega]; exact lz
      rw [e]
      exact .mul (ih (by omega) z lz' nz) gy
  apply go (2*q-2*a) (by omega) x _ near
  rwa [show 2*q-(2*q-2*a)-1=2*a-1 by omega]

/-- A stronger ordinary relative class certificate always lowers to
the coarse depth needed for this argument. -/
theorem lower_rel {m n : Nat} {x y : W (Fin d)} (h : Rel m false x y) (mn : n≤m) :
    Rel n false x y := by
  induction h with
  | exactEq e => exact .exactEq e
  | high i j p mp => exact .high i j p (by omega)
  | swap _ _ _ _ _ e _ => contradiction
  | sym _ ih => exact ih.sym
  | join _ _ ih ih' => exact ih.join ih'
  | mul _ _ ih ih' => exact .mul ih ih'

theorem generated_at_depth (T : Triple (Fin d)) (za : w T.a=0) (zb : w T.b=0)
    (zc : w T.c=0) (arch : Arch K) {c : K} (ha : 0<a)
    (qw : ∀ j, a+w j≤q)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    (x : W (Fin d)) {m : Nat} (hm : 2*a≤m+1)
    (low : Rel m false x 1) (near : ColumnNear a w x) :
    Generated a w (OrderedWordEndpoint.readW r x) :=
  generated T za zb zc arch ha qw rp rl rc tiny x (lower_rel low (by omega)) near

#print axioms active_patch
#print axioms generated
#print axioms generated_at_depth
end SFTDimension.WeightedJetDescent
