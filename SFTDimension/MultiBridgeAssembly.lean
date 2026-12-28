import SFTDimension.MultiBridgeImage

/-! Simultaneous component matching for a single positive product.
No finite counting or arbitrary choices of component conjugacies. -/
namespace SFTDimension.MultiBridgeAssembly
open Bipartite BridgeTransport Components MultiBridgeImage
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Two-level recurrent graphs, with no isolated components. -/
structure Shape (A : Mat d d) : Prop where
  recurrent : ∀ i, Reach A i i
  extreme : ∀ C : Component A, Initial C ∨ Terminal C
  separated : ∀ C : Component A, Initial C → Terminal C → False

/-- All the diagonal products come from a single ambient W. -/
structure Match (W : Mat d e) where
  go : Component A → Component B
  inj : Function.Injective go
  onto : Function.Surjective go
  initial : ∀ C, Initial C → Initial (go C)
  terminal : ∀ C, Terminal C → Terminal (go C)
  product : ∀ C, Product C.matrix (go C).matrix
    (BridgeDecompose.block W C.members.get (go C).members.get)
  initialSupport : ∀ C, Initial C →
    ∀ j ∈ (go C).members, ∀ i, 0 < mult W i j → i ∈ C.members
  terminalSupport : ∀ C, Terminal C →
    ∀ i ∈ C.members, ∀ j, 0 < mult W i j → j ∈ (go C).members
  order : ∀ C D, C.Precedes D ↔ (go C).Precedes (go D)

theorem initial_precedes_eq {C D : Component A} (h : Initial D)
    (p : C.Precedes D) : C = D := by
  obtain ⟨i,hi⟩ := C.nonempty
  obtain ⟨j,hj⟩ := D.nonempty
  exact Component.eq_of_shared hi (h j hj i (p i hi j hj))

theorem terminal_precedes_eq {C D : Component A} (h : Terminal C)
    (p : C.Precedes D) : C = D := by
  obtain ⟨i,hi⟩ := C.nonempty
  obtain ⟨j,hj⟩ := D.nonempty
  exact Component.eq_of_shared (h i hi j (p i hi j hj)) hj

/-- Every extreme component can be extracted, and the individual cuts
are coherent: together they give a single component-poset bijection.
Surjectivity is proved via the common reverse factor, not by counting. -/
theorem matching (ha : Shape A) (hb : Shape B) {W : Mat d e}
    (h : Product A B W) : Nonempty (Match (A:=A) (B:=B) W) := by
  classical
  have ex (C : Component A) : ∃ D : Component B,
      (Initial C → Initial D) ∧ (Terminal C → Terminal D) ∧
      Product C.matrix D.matrix
        (BridgeDecompose.block W C.members.get D.members.get) ∧
      (Initial C → ∀ j ∈ D.members, ∀ i, 0 < mult W i j → i ∈ C.members) ∧
      (Terminal C → ∀ i ∈ C.members, ∀ j, 0 < mult W i j → j ∈ D.members) := by
    rcases ha.extreme C with hc | hc
    · obtain ⟨D,hd,p,sup,_⟩ := extract_initial h hb.recurrent C hc
      exact ⟨D,fun _ => hd,fun x => (ha.separated C hc x).elim,p,
        fun _ => sup,fun x => (ha.separated C hc x).elim⟩
    · obtain ⟨D,hd,p,sup,_⟩ := extract_terminal h hb.recurrent C hc
      exact ⟨D,fun x => (ha.separated C x hc).elim,fun _ => hd,p,
        fun x => (ha.separated C x hc).elim,fun _ => sup⟩
  let go (C : Component A) := (ex C).choose
  have init (C : Component A) : Initial C → Initial (go C) := (ex C).choose_spec.1
  have term (C : Component A) : Terminal C → Terminal (go C) := (ex C).choose_spec.2.1
  have prod (C : Component A) : Product C.matrix (go C).matrix
      (BridgeDecompose.block W C.members.get (go C).members.get) := (ex C).choose_spec.2.2.1
  have initSup (C : Component A) : Initial C →
      ∀ j ∈ (go C).members, ∀ i, 0 < mult W i j → i ∈ C.members := (ex C).choose_spec.2.2.2.1
  have termSup (C : Component A) : Terminal C →
      ∀ i ∈ C.members, ∀ j, 0 < mult W i j → j ∈ (go C).members := (ex C).choose_spec.2.2.2.2
  obtain ⟨V,m,se⟩ := BridgeProducts.shift_equivalence h
  have revInit (C : Component A) (hi : Initial C) {i : Fin d}
      (hm : i ∈ C.members) {j : Fin e} (pos : 0 < mult V j i) :
      j ∈ (go C).members := reverse_initial se hi (prod C) hm pos (init C hi)
  have revTerm (C : Component A) (ht : Terminal C) {j : Fin e}
      (hm : j ∈ (go C).members) {i : Fin d} (pos : 0 < mult V j i) :
      i ∈ C.members := reverse_terminal se ht (prod C) hm pos
  have inject : Function.Injective go := by
    intro C D eq
    rcases ha.extreme C with ci | ct <;> rcases ha.extreme D with di | dt
    · obtain ⟨j,hj⟩ := (go C).nonempty
      obtain ⟨i,hi⟩ := se_column se hb.recurrent j
      exact Component.eq_of_shared (initSup C ci j hj i hi)
        (initSup D di j (eq ▸ hj) i hi)
    · exact (hb.separated (go C) (init C ci) (eq.symm ▸ term D dt)).elim
    · exact (hb.separated (go C) (eq.symm ▸ init D di) (term C ct)).elim
    · obtain ⟨j,hj⟩ := (go C).nonempty
      obtain ⟨i,hi⟩ := se_row (reverse_se se) hb.recurrent j
      exact Component.eq_of_shared (revTerm C ct hj hi) (revTerm D dt (eq ▸ hj) hi)
  have surject : Function.Surjective go := by
    intro D
    obtain ⟨v,hv⟩ := D.nonempty
    rcases hb.extreme D with di | dt
    · obtain ⟨w,hw⟩ := recurrent_column hb.recurrent m v
      have hwD := initial_power di hv hw
      have eq : V.thenM W = B.pow m := Mat.ext (funext se.sr)
      rw [←eq] at hw
      obtain ⟨i,hi,hi'⟩ := split_pos hw
      let C := Component.atVertex (ha.recurrent i)
      have hm : i ∈ C.members := mem_vertices.mpr ⟨ha.recurrent i,ha.recurrent i⟩
      rcases ha.extreme C with ci | ct
      · exact ⟨C,Component.eq_of_shared (revInit C ci hm hi) hwD⟩
      · have ge : go C = D := Component.eq_of_shared (termSup C ct i hm v hi') hv
        exact (hb.separated D di (ge ▸ term C ct)).elim
    · obtain ⟨w,hw⟩ := recurrent_row hb.recurrent m v
      have hwD := terminal_power dt hv hw
      have eq : V.thenM W = B.pow m := Mat.ext (funext se.sr)
      rw [←eq] at hw
      obtain ⟨i,hi,hi'⟩ := split_pos hw
      let C := Component.atVertex (ha.recurrent i)
      have hm : i ∈ C.members := mem_vertices.mpr ⟨ha.recurrent i,ha.recurrent i⟩
      rcases ha.extreme C with ci | ct
      · have ge : go C = D := Component.eq_of_shared (revInit C ci hm hi) hv
        exact (hb.separated D (ge ▸ init C ci) dt).elim
      · exact ⟨C,Component.eq_of_shared (termSup C ct i hm w hi') hwD⟩
  refine ⟨⟨go,inject,surject,init,term,prod,initSup,termSup,?_⟩⟩
  intro C D
  rcases ha.extreme C with ci | ct <;> rcases ha.extreme D with di | dt
  · exact ⟨fun p => (congrArg go (initial_precedes_eq di p)) ▸ .refl _,
      fun p => (inject (initial_precedes_eq (init D di) p)) ▸ .refl _⟩
  · exact matched_precedes se ci dt (init C ci) (term D dt) (prod C) (prod D)
      (initSup C ci) (termSup D dt) ha.recurrent hb.recurrent
  · exact ⟨fun p => (congrArg go (terminal_precedes_eq ct p)) ▸ .refl _,
      fun p => (inject (terminal_precedes_eq (term C ct) p)) ▸ .refl _⟩
  · exact ⟨fun p => (congrArg go (terminal_precedes_eq ct p)) ▸ .refl _,
      fun p => (inject (terminal_precedes_eq (term C ct) p)) ▸ .refl _⟩

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeUnpad BridgeDecompose Components MultiBridgeImage

/-- Pad an actual product at its endpoints, with exact padded factor. -/
theorem pad_product {a b d e : Nat} {P : Mat d d} {Q : Mat e e} {R : Mat d e}
    {i : Mat d a} {p : Mat a d} {j : Mat e b} {q : Mat b e}
    (hi : i.thenM p = Mat.id d) (hj : j.thenM q = Mat.id e)
    (h : Product P Q R) :
    Product ((p.thenM P).thenM i) ((q.thenM Q).thenM j) ((p.thenM R).thenM j) := by
  have l : Product ((p.thenM P).thenM i) P p := by
    refine .edge (elementary_of_factors p (P.thenM i) rfl ?_)
    change P.thenM (i.thenM p) = P
    rw [hi,times_id]
  have r : Product Q ((q.thenM Q).thenM j) j := by
    refine .edge (elementary_of_factors j (q.thenM Q) ?_ rfl)
    change (j.thenM q).thenM Q = Q
    rw [hj,id_times]
  exact (l.append h).append r

/-- Re-enumerating either matched component by any injection onto its
vertex set retains exactly the corresponding ambient product block. -/
theorem matched_product {d e f g : Nat} {A : Mat d d} {B : Mat e e}
    {W : Mat d e} (M : Match (A:=A) (B:=B) W) (C : Component A)
    {r : Fin f → Fin d} {s : Fin g → Fin e}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (er : ∀ i, i ∈ C.members ↔ ∃ k, r k = i)
    (es : ∀ j, j ∈ (M.go C).members ↔ ∃ k, s k = j) :
    Product (block A r r) (block B s s) (block W r s) := by
  let D := M.go C
  let p : Fin d → Bool := fun i => decide (i ∈ C.members)
  let q : Fin e → Bool := fun j => decide (j ∈ D.members)
  have ep (i : Fin d) : p i = true ↔ ∃ k, C.members.get k = i :=
    (show p i = true ↔ i ∈ C.members by simp [p]).trans
      ⟨List.get_of_mem,fun ⟨k,hk⟩ => hk ▸ List.get_mem _ k⟩
  have eq (j : Fin e) : q j = true ↔ ∃ k, D.members.get k = j :=
    (show q j = true ↔ j ∈ D.members by simp [q]).trans
      ⟨List.get_of_mem,fun ⟨k,hk⟩ => hk ▸ List.get_mem _ k⟩
  have pad := pad_product (retract C.get_injective) (retract D.get_injective) (M.product C)
  have h : Product (mask p p true A) (mask q q true B) (mask p q true W) := by
    rw [mask_block C.get_injective C.get_injective p p true ep ep,
      mask_block D.get_injective D.get_injective q q true eq eq,
      mask_block C.get_injective D.get_injective p q true ep eq]
    exact pad
  exact restrict_mask_product hr hs p q true
    (fun i => (show p i = true ↔ i ∈ C.members by simp [p]).trans (er i))
    (fun j => (show q j = true ↔ j ∈ D.members by simp [q]).trans (es j)) h

/-- An abstractly labeled bipartite graph of recurrent components.
The proofs below recover all components and the order, never assuming
that a supplied conjugacy respects these labels. -/
structure Model {I J : Type} (M : Mat d d) where
  color : Fin d → Sum I J
  joins : I → J → Prop
  onto : Function.Surjective color
  within : ∀ x y, color x = color y → Reach M x y
  allowed : ∀ x y, 0 < mult M x y → color x = color y ∨
    ∃ i j, color x = .inl i ∧ color y = .inr j ∧ joins i j
  bridge : ∀ i j, joins i j → ∃ x y,
    color x = .inl i ∧ color y = .inr j ∧ 0 < mult M x y
  out : ∀ i, ∃ j, joins i j
  incoming : ∀ j, ∃ i, joins i j

namespace Model
variable {d : Nat} {I J : Type} {M : Mat d d} (L : Model (I:=I) (J:=J) M)

def Rel (u v : Sum I J) : Prop :=
  u = v ∨ ∃ i j, u = .inl i ∧ v = .inr j ∧ L.joins i j

theorem rel_trans {u v w : Sum I J} (a : L.Rel u v) (b : L.Rel v w) : L.Rel u w := by
  rcases a with rfl | ⟨i,j,hi,hj,g⟩
  · exact b
  · rcases b with rfl | ⟨i',j',hi',_,_⟩
    · exact .inr ⟨i,j,hi,hj,g⟩
    · rw [hj] at hi'
      contradiction

theorem rel_antisymm {u v : Sum I J} (a : L.Rel u v) (b : L.Rel v u) : u = v := by
  rcases a with h | ⟨i,j,hi,hj,_⟩
  · exact h
  · rcases b with e | ⟨i',j',hi',_,_⟩
    · exact e.symm
    · rw [hj] at hi'
      contradiction

theorem reach_iff {x y : Fin d} : Reach M x y ↔ L.Rel (L.color x) (L.color y) := by
  constructor
  · intro p
    induction p with
    | edge h => exact L.allowed _ _ h
    | step h m _ ih => exact L.rel_trans (L.allowed _ _ h) ih
  · rintro (eq | ⟨i,j,hi,hj,g⟩)
    · exact L.within _ _ eq
    · obtain ⟨u,v,hu,hv,edge⟩ := L.bridge i j g
      exact (L.within x u (hi.trans hu.symm)).trans
        (Reach.trans (Route.edge edge) (L.within v y (hv.trans hj.symm)))

noncomputable def comp (u : Sum I J) : Component M :=
  Component.atVertex (L.within ((L.onto u).choose) ((L.onto u).choose) rfl)

theorem mem_comp (u : Sum I J) (v : Fin d) : v ∈ (L.comp u).members ↔ L.color v = u := by
  change v ∈ vertices M ((L.onto u).choose) ↔ _
  rw [mem_vertices,L.reach_iff,L.reach_iff,(L.onto u).choose_spec]
  exact ⟨fun ⟨a,b⟩ => L.rel_antisymm b a,fun h => ⟨.inl h.symm,.inl h⟩⟩

theorem comp_inj : Function.Injective L.comp := by
  intro u v eq
  obtain ⟨x,hx⟩ := L.onto u
  have a := (L.mem_comp u x).mpr hx
  rw [eq] at a
  exact hx.symm.trans ((L.mem_comp v x).mp a)

theorem comp_onto : Function.Surjective L.comp := by
  intro C
  obtain ⟨v,hv⟩ := C.nonempty
  exact ⟨L.color v,Component.eq_of_shared ((L.mem_comp _ _).mpr rfl) hv⟩

theorem precedes_iff (u v : Sum I J) :
    (L.comp u).Precedes (L.comp v) ↔ L.Rel u v := by
  obtain ⟨x,hx⟩ := L.onto u
  obtain ⟨y,hy⟩ := L.onto v
  rw [Component.precedes_iff ((L.mem_comp _ _).mpr hx) ((L.mem_comp _ _).mpr hy),
    L.reach_iff,hx,hy]

theorem left_initial (i : I) : Initial (L.comp (.inl i)) := by
  intro j hj v g
  have h := L.reach_iff.mp g
  rw [(L.mem_comp _ _).mp hj] at h
  apply (L.mem_comp _ _).mpr
  rcases h with q | ⟨a,b,ha,hb,_⟩
  · exact q
  · contradiction

theorem right_terminal (j : J) : Terminal (L.comp (.inr j)) := by
  intro i hi v g
  have h := L.reach_iff.mp g
  rw [(L.mem_comp _ _).mp hi] at h
  apply (L.mem_comp _ _).mpr
  rcases h with q | ⟨a,b,ha,hb,_⟩
  · exact q.symm
  · contradiction

theorem left_not_terminal (i : I) : ¬ Terminal (L.comp (.inl i)) := by
  intro h
  obtain ⟨j,hj⟩ := L.out i
  have p := (L.precedes_iff (.inl i) (.inr j)).mpr (.inr ⟨i,j,rfl,rfl,hj⟩)
  have eq := L.comp_inj (terminal_precedes_eq h p)
  contradiction

theorem right_not_initial (j : J) : ¬ Initial (L.comp (.inr j)) := by
  intro h
  obtain ⟨i,hi⟩ := L.incoming j
  have p := (L.precedes_iff (.inl i) (.inr j)).mpr (.inr ⟨i,j,rfl,rfl,hi⟩)
  have eq := L.comp_inj (initial_precedes_eq h p)
  contradiction

include L in
theorem shape : Shape M where
  recurrent v := L.within v v rfl
  extreme C := by
    obtain ⟨u,rfl⟩ := L.comp_onto C
    cases u with
    | inl i => exact .inl (L.left_initial i)
    | inr j => exact .inr (L.right_terminal j)
  separated C a b := by
    obtain ⟨u,rfl⟩ := L.comp_onto C
    cases u with
    | inl i => exact L.left_not_terminal i b
    | inr j => exact L.right_not_initial j a

end Model
end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Components MultiBridgeImage
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {I J I' J' : Type} {W : Mat d e}
variable (L : Model (I:=I) (J:=J) A) (K : Model (I:=I') (J:=J') B)

structure LabelMatch (M : Match (A:=A) (B:=B) W) where
  left : I → I'
  right : J → J'
  leftEq : ∀ i, M.go (L.comp (.inl i)) = K.comp (.inl (left i))
  rightEq : ∀ j, M.go (L.comp (.inr j)) = K.comp (.inr (right j))
  leftInj : Function.Injective left
  rightInj : Function.Injective right
  leftOnto : Function.Surjective left
  rightOnto : Function.Surjective right
  joins : ∀ i j, L.joins i j ↔ K.joins (left i) (right j)

theorem labels (M : Match (A:=A) (B:=B) W) : Nonempty (LabelMatch L K M) := by
  classical
  have ls (i : I) : ∃ t : I', M.go (L.comp (.inl i)) = K.comp (.inl t) := by
    obtain ⟨u,hu⟩ := K.comp_onto (M.go (L.comp (.inl i)))
    cases u with
    | inl t => exact ⟨t,hu.symm⟩
    | inr t =>
      exact (K.right_not_initial t (hu.symm ▸ M.initial _ (L.left_initial i))).elim
  have rs (j : J) : ∃ t : J', M.go (L.comp (.inr j)) = K.comp (.inr t) := by
    obtain ⟨u,hu⟩ := K.comp_onto (M.go (L.comp (.inr j)))
    cases u with
    | inl t => exact (K.left_not_terminal t (hu.symm ▸ M.terminal _ (L.right_terminal j))).elim
    | inr t => exact ⟨t,hu.symm⟩
  let l (i : I) := (ls i).choose
  let r (j : J) := (rs j).choose
  have le (i : I) : M.go (L.comp (.inl i)) = K.comp (.inl (l i)) := (ls i).choose_spec
  have re (j : J) : M.go (L.comp (.inr j)) = K.comp (.inr (r j)) := (rs j).choose_spec
  have li : Function.Injective l := by
    intro i j eq
    exact Sum.inl.inj (L.comp_inj (M.inj ((le i).trans ((congrArg (fun x => K.comp (.inl x)) eq).trans (le j).symm))))
  have ri : Function.Injective r := by
    intro i j eq
    exact Sum.inr.inj (L.comp_inj (M.inj ((re i).trans ((congrArg (fun x => K.comp (.inr x)) eq).trans (re j).symm))))
  refine ⟨⟨l,r,le,re,li,ri,?_,?_,?_⟩⟩
  · intro j
    obtain ⟨C,hC⟩ := M.onto (K.comp (.inl j))
    obtain ⟨u,hu⟩ := L.comp_onto C
    rw [←hu] at hC
    cases u with
    | inl i => exact ⟨i,Sum.inl.inj (K.comp_inj ((le i).symm.trans hC))⟩
    | inr i =>
      have e := K.comp_inj ((re i).symm.trans hC)
      contradiction
  · intro j
    obtain ⟨C,hC⟩ := M.onto (K.comp (.inr j))
    obtain ⟨u,hu⟩ := L.comp_onto C
    rw [←hu] at hC
    cases u with
    | inl i =>
      have e := K.comp_inj ((le i).symm.trans hC)
      contradiction
    | inr i => exact ⟨i,Sum.inr.inj (K.comp_inj ((re i).symm.trans hC))⟩
  · intro i j
    have how := M.order (L.comp (.inl i)) (L.comp (.inr j))
    rw [le,re,L.precedes_iff,K.precedes_iff] at how
    have reduce (U : Model (I:=I) (J:=J) A) (a : I) (b : J) :
        U.Rel (.inl a) (.inr b) ↔ U.joins a b := by
      unfold Model.Rel
      constructor
      · rintro (eq | ⟨x,y,hx,hy,h⟩)
        · contradiction
        · cases hx; cases hy; exact h
      · intro h; exact .inr ⟨_,_,rfl,rfl,h⟩
    have reduce' (a : I') (b : J') :
        K.Rel (.inl a) (.inr b) ↔ K.joins a b := by
      unfold Model.Rel
      constructor
      · rintro (eq | ⟨x,y,hx,hy,h⟩)
        · contradiction
        · cases hx; cases hy; exact h
      · intro h; exact .inr ⟨_,_,rfl,rfl,h⟩
    exact (reduce L i j).symm.trans (how.trans (reduce' _ _))

/-- The bipartite core and its uniquely attached leaves.
Left = core sources + one leaf for each core sink.
Right = core sinks + one leaf for each core source. -/
def taggedJoin {I J : Type} : Sum I J → Sum J I → Prop
  | .inl _, .inl _ => True
  | .inl i, .inr k => i = k
  | .inr j, .inl k => j = k
  | .inr _, .inr _ => False

namespace LabelMatch
variable {I J : Type} {d e : Nat} {A : Mat d d} {B : Mat e e} {W : Mat d e}
variable {L : Model (I:=Sum I J) (J:=Sum J I) A}
variable {K : Model (I:=Sum I J) (J:=Sum J I) B}
variable {M : Match (A:=A) (B:=B) W} (G : LabelMatch L K M)

/-- Leaf status is intrinsic to the adjacency poset: it has exactly
one strict neighbor, whereas every core component has at least two. -/
theorem right_leaf {i : I} (hL : L.joins = taggedJoin) (hK : K.joins = taggedJoin) :
    ∃ k : I, G.right (.inr i) = .inr k := by
  cases h : G.right (.inr i) with
  | inr k => exact ⟨k,rfl⟩
  | inl j =>
    obtain ⟨u,hu⟩ := G.leftOnto (.inl i)
    obtain ⟨w,hw⟩ := G.leftOnto (.inr j)
    have a : L.joins u (.inr i) := (G.joins _ _).mpr (by rw [hu,h,hK]; trivial)
    have c : L.joins w (.inr i) := (G.joins _ _).mpr (by rw [hw,h,hK]; rfl)
    rw [hL] at a c
    cases u <;> cases w <;> simp [taggedJoin] at a c
    subst_vars
    rw [hu] at hw
    contradiction

end LabelMatch
end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Components MultiBridgeImage
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {W : Mat d e}

theorem tr_product (h : Product A B W) : tr A = tr B := by
  induction h with
  | nil => rfl
  | @edge d f A B R S h =>
    have a : R.thenM S = A := Mat.ext (funext h.rs)
    have b : S.thenM R = B := Mat.ext (funext h.sr)
    rw [←a,←b]
    exact Signed.trZ_swap (Signed.integral R) (Signed.integral S)
  | append a b ih jh => exact ih.trans jh

namespace LabelMatch
variable {I J : Type}
variable {L : Model (I:=Sum I J) (J:=Sum J I) A}
variable {K : Model (I:=Sum I J) (J:=Sum J I) B}
variable {M : Match (A:=A) (B:=B) W} (G : LabelMatch L K M)

theorem left_leaf {j : J} (hL : L.joins = taggedJoin) (hK : K.joins = taggedJoin) :
    ∃ k : J, G.left (.inr j) = .inr k := by
  cases h : G.left (.inr j) with
  | inr k => exact ⟨k,rfl⟩
  | inl i =>
    obtain ⟨u,hu⟩ := G.rightOnto (.inl j)
    obtain ⟨w,hw⟩ := G.rightOnto (.inr i)
    have a : L.joins (.inr j) u := (G.joins _ _).mpr (by rw [hu,h,hK]; trivial)
    have c : L.joins (.inr j) w := (G.joins _ _).mpr (by rw [hw,h,hK]; rfl)
    rw [hL] at a c
    cases u <;> cases w <;> simp [taggedJoin] at a c
    subst_vars
    rw [hu] at hw
    contradiction

/-- Distinct fixed-point counts on the attached leaves identify every
core component under the SAME ambient product, without requiring
any priori label preservation. -/
theorem fixed_tags (hL : L.joins = taggedJoin) (hK : K.joins = taggedJoin)
    (scoreI : I → Int) (scoreJ : J → Int)
    (injI : Function.Injective scoreI) (injJ : Function.Injective scoreJ)
    (il : ∀ i, tr (L.comp (.inr (.inr i))).matrix = scoreI i)
    (ir : ∀ i, tr (K.comp (.inr (.inr i))).matrix = scoreI i)
    (jl : ∀ j, tr (L.comp (.inl (.inr j))).matrix = scoreJ j)
    (jr : ∀ j, tr (K.comp (.inl (.inr j))).matrix = scoreJ j) :
    (∀ i, G.left (.inl i) = .inl i) ∧ (∀ j, G.right (.inl j) = .inl j) := by
  have lf (j : J) : G.left (.inr j) = .inr j := by
    obtain ⟨k,hk⟩ := G.left_leaf (j:=j) hL hK
    have e := tr_product (M.product (L.comp (.inl (.inr j))))
    rw [G.leftEq,hk,jl,jr] at e
    rw [←injJ e] at hk
    exact hk
  have rf (i : I) : G.right (.inr i) = .inr i := by
    obtain ⟨k,hk⟩ := G.right_leaf (i:=i) hL hK
    have e := tr_product (M.product (L.comp (.inr (.inr i))))
    rw [G.rightEq,hk,il,ir] at e
    rw [←injI e] at hk
    exact hk
  constructor
  · intro i
    have e := (G.joins (.inl i) (.inr i)).mp (by rw [hL]; rfl)
    rw [rf,hK] at e
    cases h : G.left (.inl i) <;> rw [h] at e
    · simp [taggedJoin] at e
      exact congrArg Sum.inl e
    · exact False.elim e
  · intro j
    have e := (G.joins (.inr j) (.inl j)).mp (by rw [hL]; rfl)
    rw [lf,hK] at e
    cases h : G.right (.inl j) <;> rw [h] at e
    · simp [taggedJoin] at e
      exact congrArg Sum.inl e.symm
    · exact False.elim e

end LabelMatch
end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge MultiBridgeImage

/-- Finite Cartesian block index, with coordinate in the contiguous
inner group. These maps do not assume dimensions positive; a vertex
index itself supplies the needed positivity. -/
def ix {n d : Nat} (i : Fin n) (j : Fin d) : Fin (n*d) :=
  ⟨j.val+d*i.val, by
    have le := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul,Nat.mul_comm i.val d] at le
    omega⟩

def row {n d : Nat} (k : Fin (n*d)) : Fin n :=
  ⟨k.val/d,(Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos k))).mpr k.isLt⟩

def col {n d : Nat} (k : Fin (n*d)) : Fin d :=
  ⟨k.val%d,Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos k))⟩

theorem ix_row_col {n d : Nat} (k : Fin (n*d)) : ix (row k) (col k) = k :=
  Fin.ext (Nat.mod_add_div k.val d)

@[simp] theorem row_ix {n d : Nat} (i : Fin n) (j : Fin d) : row (ix i j) = i := by
  apply Fin.ext
  change (j.val+d*i.val)/d = i.val
  rw [Nat.add_mul_div_left _ _ (Fin.pos j),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

@[simp] theorem col_ix {n d : Nat} (i : Fin n) (j : Fin d) : col (ix i j) = j := by
  apply Fin.ext
  change (j.val+d*i.val)%d = j.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem ix_inj_right {n d : Nat} (i : Fin n) : Function.Injective (ix i : Fin d → Fin _) :=
  fun _ _ h => by simpa using congrArg col h

def slice {n d : Nat} (v : Vec (n*d)) (i : Fin n) : Vec d := fun j => v (ix i j)

/-- Diagonal family of equal-size rectangular factors. -/
def diagonal {n d e : Nat} (F : Fin n → Mat d e) : Mat (n*d) (n*e) where
  act x j := F (row j) (slice x (row j)) (col j)
  add x y j := (F (row j)).add (slice x (row j)) (slice y (row j)) (col j)
  pos _ h j := (F (row j)).pos _ (fun k => h (ix (row j) k)) (col j)

theorem slice_diagonal {n d e : Nat} (F : Fin n → Mat d e) (x : Vec (n*d)) (i : Fin n) :
    slice (diagonal F x) i = F i (slice x i) := by
  funext k
  simp [slice,diagonal]

theorem diagonal_mul {n d e f : Nat} (X : Fin n → Mat d e) (Y : Fin n → Mat e f) :
    (diagonal X).thenM (diagonal Y) = diagonal (fun i => (X i).thenM (Y i)) := by
  apply Mat.ext
  funext x j
  change Y (row j) (slice (diagonal X x) (row j)) (col j) = _
  rw [slice_diagonal]
  rfl

theorem diagonal_id (n d : Nat) : diagonal (fun _ : Fin n => Mat.id d) = Mat.id (n*d) := by
  apply Mat.ext
  funext x j
  change x (ix (row j) (col j)) = x j
  rw [ix_row_col]

theorem diagonal_pow {n d : Nat} (F : Fin n → Mat d d) (k : Nat) :
    (diagonal F).pow k = diagonal (fun i => (F i).pow k) := by
  induction k with
  | zero => exact (diagonal_id n d).symm
  | succ k ih =>
    change ((diagonal F).pow k).thenM (diagonal F) = _
    rw [ih,diagonal_mul]
    rfl

theorem diagonal_repeat_product {n d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}
    (p : Product A B R) :
    Product (diagonal (fun _ : Fin n => A)) (diagonal (fun _ : Fin n => B))
      (diagonal (fun _ : Fin n => R)) := by
  induction p with
  | nil A =>
    rw [diagonal_id]
    exact .nil _
  | @edge d e A B R S h =>
    have rs : R.thenM S = A := Mat.ext (funext h.rs)
    have sr : S.thenM R = B := Mat.ext (funext h.sr)
    exact .edge (elementary_of_factors _ (diagonal (fun _ : Fin n => S))
      (by rw [diagonal_mul,rs]) (by rw [diagonal_mul,sr]))
  | append a b ih jh =>
    have q := ih.append jh
    rw [diagonal_mul] at q
    exact q

/-- Any uniformly sized grid of connecting blocks. -/
def grid {n m d e : Nat} (X : Fin n → Fin m → Mat d e) : Mat (n*d) (m*e) where
  act v j := ((List.finRange n).map fun i => X i (row j) (slice v i) (col j)).sum
  add v w j := by
    induction List.finRange n with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons] at *
      have he := (X i (row j)).add (slice v i) (slice w i) (col j)
      change X i (row j) (slice (fun k => v k + w k) i) (col j) = _ at he
      omega
  pos v h j := by
    dsimp only
    induction List.finRange n with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_nonneg ((X i (row j)).pos _ (fun k => h (ix i k)) (col j)) ih

private theorem list_pick {ι : Type} [DecidableEq ι] (l : List ι)
    (nodup : l.Nodup) (i : ι) (x : Int) :
    (l.map fun j => if j = i then x else 0).sum = if i ∈ l then x else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons,List.sum_cons,ih nd]
    by_cases h : a = i
    · subst a; simp [nm]
    · simp [h,Ne.symm h]

private theorem finRange_nodup (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

theorem slice_unit {n d : Nat} (i k : Fin n) (j : Fin d) :
    slice (unitVec (ix i j)) k = if k = i then unitVec j else fun _ => 0 := by
  funext a
  change unitVec (ix i j) (ix k a) = _
  by_cases h : k = i
  · subst k
    by_cases h : j = a
    · subst a; simp [unitVec]
    · have ne : ix i j ≠ ix i a := fun e => h (ix_inj_right i e)
      simp [unitVec,h,ne]
  · have ne : ix i j ≠ ix k a := fun e => h (by simpa using (congrArg row e).symm)
    simp [unitVec,h,ne]

theorem diagonal_entry {n d e : Nat} (F : Fin n → Mat d e)
    (i j : Fin n) (u : Fin d) (v : Fin e) :
    mult (diagonal F) (ix i u) (ix j v) = if i = j then mult (F i) u v else 0 := by
  change ((diagonal F) (unitVec (ix i u)) (ix j v)).toNat = _
  simp only [diagonal,row_ix,col_ix,slice_unit]
  by_cases h : i = j
  · subst j; simp [mult]
  · simp [h,Ne.symm h]

theorem grid_entry {n m d e : Nat} (X : Fin n → Fin m → Mat d e)
    (i : Fin n) (j : Fin m) (u : Fin d) (v : Fin e) :
    mult (grid X) (ix i u) (ix j v) = mult (X i j) u v := by
  change (((List.finRange n).map fun k =>
    X k (row (ix j v)) (slice (unitVec (ix i u)) k) (col (ix j v))).sum).toNat = _
  simp only [row_ix,col_ix,slice_unit]
  have e : (List.finRange n).map (fun k => X k j (if k = i then unitVec u else fun _ => 0) v) =
      (List.finRange n).map (fun k => if k = i then X i j (unitVec u) v else 0) := by
    apply List.map_congr_left
    intro k _
    by_cases h : k = i <;> simp [h]
  rw [e,list_pick _ (finRange_nodup _),if_pos (List.mem_finRange _)]
  rfl

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge MultiBridgeImage

private theorem lin_sum {α : Type} {d e : Nat} (M : Mat d e)
    (l : List α) (F : α → Vec d) (j : Fin e) :
    M (fun k => (l.map fun a => F a k).sum) j =
      (l.map fun a => M (F a) j).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [M.add,ih]

theorem grid_mul_diagonal {n m d e f : Nat} (X : Fin n → Fin m → Mat d e)
    (Y : Fin m → Mat e f) :
    (grid X).thenM (diagonal Y) = grid (fun i j => (X i j).thenM (Y j)) := by
  apply Mat.ext
  funext v j
  change Y (row j) (slice (grid X v) (row j)) (col j) = _
  have eq : slice (grid X v) (row j) =
      fun k => ((List.finRange n).map fun i => X i (row j) (slice v i) k).sum := by
    funext k
    simp [slice,grid]
  rw [eq,lin_sum]
  rfl

/-- Dimensions are transported by equality only (no time change). -/
def castMat {a b d e : Nat} (ha : a = d) (hb : b = e) (M : Mat a b) : Mat d e :=
  ha ▸ hb ▸ M

theorem cast_mult {a b d e : Nat} (ha : a = d) (hb : b = e) (M : Mat a b)
    (i : Fin a) (j : Fin b) :
    mult (castMat ha hb M) (Fin.cast ha i) (Fin.cast hb j) = mult M i j := by
  subst d; subst e; rfl

theorem cast_product {a b d e : Nat} (ha : a = d) (hb : b = e)
    {A : Mat a a} {B : Mat b b} {R : Mat a b} (p : Product A B R) :
    Product (castMat ha ha A) (castMat hb hb B) (castMat ha hb R) := by
  subst d; subst e; exact p

theorem ix_group_left {n m d : Nat} (i : Fin n) (u : Fin d) :
    ix (i.castAdd m) u = Fin.cast (Nat.add_mul n m d).symm ((ix i u).castAdd (m*d)) := by
  apply Fin.ext
  rfl

theorem ix_group_right {n m d : Nat} (i : Fin m) (u : Fin d) :
    ix (i.natAdd n) u = Fin.cast (Nat.add_mul n m d).symm ((ix i u).natAdd (n*d)) := by
  apply Fin.ext
  change u.val+d*(n+i.val) = n*d+(u.val+d*i.val)
  rw [Nat.mul_add,Nat.mul_comm d n]
  omega

/-- Split equal-size diagonal blocks into two groups: exact matrix
equality, via the explicit contiguous finite index cast. -/
theorem diagonal_split {n m d e : Nat} (F : Fin n → Mat d e) (G : Fin m → Mat d e) :
    diagonal (Fin.addCases F G) =
      castMat (Nat.add_mul n m d).symm (Nat.add_mul n m e).symm
        (diag (diagonal F) (diagonal G)) := by
  apply BridgeTransport.mult_ext
  intro i j
  rw [←ix_row_col i,←ix_row_col j,diagonal_entry]
  cases row i using Fin.addCases with
  | left a =>
    cases row j using Fin.addCases with
    | left b =>
      rw [ix_group_left,ix_group_left,cast_mult,diag,BridgeDecompose.tl,diagonal_entry]
      by_cases h : a = b
      · subst b; simp
      · have ne : a.castAdd m ≠ b.castAdd m := fun q => h (Fin.ext (congrArg (fun z : Fin (n+m) => z.val) q))
        simp [h,ne]
    | right b =>
      rw [ix_group_left,ix_group_right,cast_mult,diag,BridgeDecompose.tr]
      have ne : a.castAdd m ≠ b.natAdd n := by
        intro q
        have v := congrArg (fun z : Fin (n+m) => z.val) q
        simp only [Fin.val_castAdd,Fin.val_natAdd] at v
        omega
      simp [ne,zero,mult]
  | right a =>
    cases row j using Fin.addCases with
    | left b =>
      rw [ix_group_right,ix_group_left,cast_mult,diag,BridgeDecompose.bl]
      have ne : a.natAdd n ≠ b.castAdd m := by
        intro q
        have v := congrArg (fun z : Fin (n+m) => z.val) q
        simp only [Fin.val_castAdd,Fin.val_natAdd] at v
        omega
      simp [ne]
    | right b =>
      rw [ix_group_right,ix_group_right,cast_mult,diag,BridgeDecompose.br,diagonal_entry]
      by_cases h : a = b
      · subst b; simp
      · have ne : a.natAdd n ≠ b.natAdd n := fun q => h (Fin.ext (by
          have v := congrArg (fun z : Fin (n+m) => z.val) q
          simp only [Fin.val_natAdd] at v
          omega))
        simp [h,ne]

theorem diagonal_split_product {n m d e : Nat}
    {A : Fin n → Mat d d} {B : Fin n → Mat e e} {R : Fin n → Mat d e}
    {C : Fin m → Mat d d} {D : Fin m → Mat e e} {S : Fin m → Mat d e}
    (p : Product (diagonal A) (diagonal B) (diagonal R))
    (q : Product (diagonal C) (diagonal D) (diagonal S)) :
    Product (diagonal (Fin.addCases A C)) (diagonal (Fin.addCases B D))
      (diagonal (Fin.addCases R S)) := by
  rw [diagonal_split,diagonal_split,diagonal_split]
  exact cast_product _ _ (product_diag p q)

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge Components MultiBridgeImage
variable {n m d e : Nat}

def table (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) : Mat (n*d + m*e) (n*d + m*e) :=
  upper (diagonal P) (grid X) (diagonal Q)

def sx (i : Fin n) (u : Fin d) : Fin (n*d+m*e) := (ix i u).castAdd (m*e)
def tx (j : Fin m) (v : Fin e) : Fin (n*d+m*e) := (ix j v).natAdd (n*d)

theorem sx_inj (i : Fin n) : Function.Injective (sx (m:=m) (e:=e) i : Fin d → _) := by
  intro u v h
  apply ix_inj_right i
  exact Fin.ext (congrArg (fun z : Fin (n*d+m*e) => z.val) h)

theorem tx_inj (j : Fin m) : Function.Injective (tx (n:=n) (d:=d) j : Fin e → _) := by
  intro u v h
  apply ix_inj_right j
  apply Fin.ext
  have v := congrArg (fun z : Fin (n*d+m*e) => z.val) h
  simp only [tx,Fin.val_natAdd] at v
  omega

theorem ss_entry (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i j : Fin n) (u v : Fin d) :
    mult (table P X Q) (sx (m:=m) (e:=e) i u) (sx (m:=m) (e:=e) j v) =
      if i = j then mult (P i) u v else 0 := by
  rw [table,sx,sx,BridgeDecompose.tl,diagonal_entry]

theorem st_entry (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i : Fin n) (j : Fin m) (u : Fin d) (v : Fin e) :
    mult (table P X Q) (sx (m:=m) (e:=e) i u) (tx (n:=n) (d:=d) j v) = mult (X i j) u v := by
  rw [table,sx,tx,BridgeDecompose.tr,grid_entry]

theorem ts_entry (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i : Fin m) (j : Fin n) (u : Fin e) (v : Fin d) :
    mult (table P X Q) (tx (n:=n) (d:=d) i u) (sx (m:=m) (e:=e) j v) = 0 := by
  rw [table,tx,sx,BridgeDecompose.bl]

theorem tt_entry (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i j : Fin m) (u v : Fin e) :
    mult (table P X Q) (tx (n:=n) (d:=d) i u) (tx (n:=n) (d:=d) j v) =
      if i = j then mult (Q i) u v else 0 := by
  rw [table,tx,tx,BridgeDecompose.br,diagonal_entry]

def color (n m d e : Nat) : Fin (n*d+m*e) → Sum (Fin n) (Fin m) :=
  Fin.addCases (fun x => .inl (row x)) (fun y => .inr (row y))

@[simp] theorem color_sx (i : Fin n) (u : Fin d) :
    color n m d e (sx (m:=m) (e:=e) i u) = .inl i := by
  simp [color,sx]

@[simp] theorem color_tx (j : Fin m) (v : Fin e) :
    color n m d e (tx (n:=n) (d:=d) j v) = .inr j := by
  simp [color,tx]

/-- Every path in a principal block remains a path in the full matrix. -/
theorem lift_reach {p q : Nat} {C : Mat p p} {M : Mat q q} (r : Fin p → Fin q)
    (h : ∀ i j, mult C i j = mult M (r i) (r j)) {i j : Fin p}
    (g : Reach C i j) : Reach M (r i) (r j) := by
  induction g with
  | edge g => exact Route.edge (by rwa [←h])
  | @step i j k g _ _ ih => exact Route.step (by rwa [←h]) (List.mem_finRange _) ih

theorem primitive_reach {p : Nat} {M : Mat p p} (h : Primitive M) (i j : Fin p) :
    Reach M i j := by
  obtain ⟨k,hk,hp⟩ := BridgeGrowth.powers_positive h
  exact positive_power_reach hk (hp k (by omega) i j)

def table_model {P : Fin n → Mat d d} {X : Fin n → Fin m → Mat d e}
    {Q : Fin m → Mat e e}
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, Primitive (P i)) (hq : ∀ j, Primitive (Q j))
    (ho : ∀ i, ∃ j, BridgeGrowth.PositiveEntry (X i j))
    (hi : ∀ j, ∃ i, BridgeGrowth.PositiveEntry (X i j)) :
    Model (I:=Fin n) (J:=Fin m) (table P X Q) := by
  refine ⟨color n m d e, fun i j => BridgeGrowth.PositiveEntry (X i j),?_,?_,?_,?_,ho,hi⟩
  · intro j
    cases j with
    | inl i => exact ⟨sx (m:=m) (e:=e) i ⟨0,hd⟩,color_sx i _⟩
    | inr j => exact ⟨tx (n:=n) (d:=d) j ⟨0,he⟩,color_tx j _⟩
  · intro i j
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        intro h
        have eq : row i = row j := by simpa [color] using h
        have go := lift_reach (M:=table P X Q) (sx (m:=m) (e:=e) (row i))
          (fun u v => by rw [ss_entry,if_pos rfl])
          (primitive_reach (hp (row i)) (col i) (col j))
        have a : sx (m:=m) (e:=e) (row i) (col i) = i.castAdd (m*e) := by simp [sx,ix_row_col]
        have b : sx (m:=m) (e:=e) (row i) (col j) = j.castAdd (m*e) := by rw [eq]; simp [sx,ix_row_col]
        rwa [a,b] at go
      | right j => intro h; simp [color] at h
    | right i =>
      cases j using Fin.addCases with
      | left j => intro h; simp [color] at h
      | right j =>
        intro h
        have eq : row i = row j := by simpa [color] using h
        have go := lift_reach (M:=table P X Q) (tx (n:=n) (d:=d) (row i))
          (fun u v => by rw [tt_entry,if_pos rfl])
          (primitive_reach (hq (row i)) (col i) (col j))
        have a : tx (n:=n) (d:=d) (row i) (col i) = i.natAdd (n*d) := by simp [tx,ix_row_col]
        have b : tx (n:=n) (d:=d) (row i) (col j) = j.natAdd (n*d) := by rw [eq]; simp [tx,ix_row_col]
        rwa [a,b] at go
  · intro i j h
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        by_cases eq : row i = row j
        · exact .inl (by simp [color,eq])
        · rw [←ix_row_col i,←ix_row_col j,show (ix (row i) (col i)).castAdd (m*e) =
            sx (m:=m) (e:=e) (row i) (col i) from rfl,
            show (ix (row j) (col j)).castAdd (m*e) = sx (m:=m) (e:=e) (row j) (col j) from rfl,
            ss_entry,if_neg eq] at h
          omega
      | right j =>
        refine .inr ⟨row i,row j,by simp [color],by simp [color],col i,col j,?_⟩
        rw [←ix_row_col i,←ix_row_col j,show (ix (row i) (col i)).castAdd (m*e) =
          sx (m:=m) (e:=e) (row i) (col i) from rfl,
          show (ix (row j) (col j)).natAdd (n*d) = tx (n:=n) (d:=d) (row j) (col j) from rfl,
          st_entry] at h
        exact h
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        rw [←ix_row_col i,←ix_row_col j,show (ix (row i) (col i)).natAdd (n*d) =
          tx (n:=n) (d:=d) (row i) (col i) from rfl,
          show (ix (row j) (col j)).castAdd (m*e) = sx (m:=m) (e:=e) (row j) (col j) from rfl,
          ts_entry] at h
        omega
      | right j =>
        by_cases eq : row i = row j
        · exact .inl (by simp [color,eq])
        · rw [←ix_row_col i,←ix_row_col j,show (ix (row i) (col i)).natAdd (n*d) =
            tx (n:=n) (d:=d) (row i) (col i) from rfl,
            show (ix (row j) (col j)).natAdd (n*d) = tx (n:=n) (d:=d) (row j) (col j) from rfl,
            tt_entry,if_neg eq] at h
          omega
  · intro i j h
    obtain ⟨u,v,pos⟩ := h
    exact ⟨sx (m:=m) (e:=e) i u,tx (n:=n) (d:=d) j v,color_sx i u,color_tx j v,
      by rw [st_entry]; exact pos⟩

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum

private theorem sum_append_int (xs ys : List Int) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega

private theorem sum_perm_int {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans p q ih jh => exact ih.trans jh

private theorem sum_filter_zero {α : Type} (l : List α) (test : α → Bool)
    (F : α → Int) (zero : ∀ a ∈ l, test a = false → F a = 0) :
    (l.map F).sum = ((l.filter test).map F).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih (fun a ha => zero a (List.mem_cons_of_mem _ ha)),
        List.filter_cons]
    split
    · rfl
    · have hfalse : test a = false := by
        cases ht : test a
        · rfl
        · contradiction
      rw [zero a List.mem_cons_self hfalse,Int.zero_add]

/-- Every intermediate coordinate outside two disjoint selected
component lists contributes zero to a matrix entry of a product. -/
theorem sum_two {a b d : Nat} {u : Fin a → Fin d} {v : Fin b → Fin d}
    (hu : Function.Injective u) (hv : Function.Injective v) (dis : ∀ i j, u i ≠ v j)
    (F : Fin d → Int) (hz : ∀ k, (∀ i, u i ≠ k) → (∀ j, v j ≠ k) → F k = 0) :
    ((List.finRange d).map F).sum =
      ((List.finRange a).map fun i => F (u i)).sum +
      ((List.finRange b).map fun j => F (v j)).sum := by
  let l := (List.finRange a).map u ++ (List.finRange b).map v
  have nd : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ((finRange_nodup a).imp fun e h => e (hu h)),
      List.pairwise_map.mpr ((finRange_nodup b).imp fun e h => e (hv h)),?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact dis i j
  let test (k : Fin d) : Bool := decide (k ∈ l)
  have fnd : ((List.finRange d).filter test).Nodup :=
    List.Nodup.sublist List.filter_sublist (finRange_nodup d)
  have perm : ((List.finRange d).filter test).Perm l := by
    apply List.perm_iff_count.mpr
    intro k
    simp only [fnd.count,nd.count,List.mem_filter,List.mem_finRange,true_and,test,
      decide_eq_true_eq]
  have z (k : Fin d) (_ : k ∈ List.finRange d) (hk : test k = false) : F k = 0 := by
    have h : k ∉ l := by simpa [test] using hk
    exact hz k (fun i eq => h (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,eq⟩))))
      (fun j eq => h (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,eq⟩))))
  rw [sum_filter_zero _ test F z,sum_perm_int (perm.map F)]
  simp only [l,List.map_append,List.map_map,Function.comp_def,sum_append_int]

theorem val_block {a b d e : Nat} (M : Mat d e) (r : Fin a → Fin d)
    (s : Fin b → Fin e) (i : Fin a) (j : Fin b) :
    val (block M r s) (i,j) = val M (r i,s j) := by
  rw [val,←mult_cast,block_mult,mult_cast]
  rfl

theorem block_mul_split {a b d e f g h : Nat} (M : Mat d e) (N : Mat e f)
    (r : Fin a → Fin d) (s : Fin b → Fin f)
    (u : Fin g → Fin e) (v : Fin h → Fin e)
    (hu : Function.Injective u) (hv : Function.Injective v) (dis : ∀ i j, u i ≠ v j)
    (hz : ∀ i j k, (∀ l, u l ≠ k) → (∀ l, v l ≠ k) →
      mult M (r i) k = 0 ∨ mult N k (s j) = 0) :
    block (M.thenM N) r s =
      plus ((block M r u).thenM (block N u s)) ((block M r v).thenM (block N v s)) := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  change val (block (M.thenM N) r s) (i,j) =
    val ((block M r u).thenM (block N u s)) (i,j) +
      val ((block M r v).thenM (block N v s)) (i,j)
  simp only [val_block,val_mul]
  have go := sum_two hu hv dis (fun k => val M (r i,k) * val N (k,s j))
    (fun k he hf => by
      rcases hz i j k he hf with x | y
      · change M (unitVec (r i)) k * _ = 0
        rw [←mult_cast,x]; simp
      · change _ * N (unitVec k) (s j) = 0
        rw [←mult_cast,y]; simp)
  -- Expand the entries of the four restricted factors.
  simpa only [val_block] using go

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum Components

/-- All four terms of the bridge intertwining equation are exact
restrictions of one ambient matrix equality. No additional summands
can enter from a third component. -/
theorem offdiag {d e a b c f : Nat} {A : Mat d d} {B : Mat e e}
    {I J I' J' : Type} {W : Mat d e}
    {L : Model (I:=I) (J:=J) A} {K : Model (I:=I') (J:=J') B}
    {M : Match (A:=A) (B:=B) W} (G : LabelMatch L K M)
    (h : Product A B W) (i : I) (j : J)
    {r : Fin a → Fin d} {u : Fin b → Fin d}
    {s : Fin c → Fin e} {v : Fin f → Fin e}
    (ri : Function.Injective r) (ui : Function.Injective u)
    (si : Function.Injective s) (vi : Function.Injective v)
    (hr : ∀ k, L.color k = .inl i ↔ ∃ z, r z = k)
    (hu : ∀ k, L.color k = .inr j ↔ ∃ z, u z = k)
    (hs : ∀ k, K.color k = .inl (G.left i) ↔ ∃ z, s z = k)
    (hv : ∀ k, K.color k = .inr (G.right j) ↔ ∃ z, v z = k) :
    plus ((block A r r).thenM (block W r v)) ((block A r u).thenM (block W u v)) =
      plus ((block W r s).thenM (block B s v)) ((block W r v).thenM (block B v v)) := by
  have cr (z) : L.color (r z) = .inl i := (hr _).mpr ⟨z,rfl⟩
  have cu (z) : L.color (u z) = .inr j := (hu _).mpr ⟨z,rfl⟩
  have cs (z) : K.color (s z) = .inl (G.left i) := (hs _).mpr ⟨z,rfl⟩
  have cv (z) : K.color (v z) = .inr (G.right j) := (hv _).mpr ⟨z,rfl⟩
  have du (x y) : r x ≠ u y := by
    intro eq
    have q := cr x
    rw [eq,cu] at q
    -- use the equality of colors at these particular indices
    contradiction
  have dv (x y) : s x ≠ v y := by
    intro eq
    have q := cs x
    rw [eq,cv] at q
    contradiction
  have left : block (A.thenM W) r v =
      plus ((block A r r).thenM (block W r v)) ((block A r u).thenM (block W u v)) := by
    apply block_mul_split A W r v r u ri ui du
    intro x y k nr nu
    by_cases pa : mult A (r x) k = 0
    · exact .inl pa
    by_cases pw : mult W k (v y) = 0
    · exact .inr pw
    exfalso
    rcases L.allowed _ _ (by omega : 0 < mult A (r x) k) with eq | ⟨i',j',_,hk,_⟩
    · obtain ⟨z,hz⟩ := (hr k).mp (eq.symm.trans (cr x))
      exact nr z hz
    · have mem := (L.mem_comp (.inr j') k).mpr hk
      have dest := M.terminalSupport _ (L.right_terminal j') k mem (v y) (by omega)
      rw [G.rightEq] at dest
      have col := (K.mem_comp _ _).mp dest
      rw [cv] at col
      have ej : j = j' := G.rightInj (Sum.inr.inj col)
      subst j'
      obtain ⟨z,hz⟩ := (hu k).mp hk
      exact nu z hz
  have right : block (W.thenM B) r v =
      plus ((block W r s).thenM (block B s v)) ((block W r v).thenM (block B v v)) := by
    apply block_mul_split W B r v s v si vi dv
    intro x y k ns nv
    by_cases pw : mult W (r x) k = 0
    · exact .inl pw
    by_cases pb : mult B k (v y) = 0
    · exact .inr pb
    exfalso
    rcases K.allowed _ _ (by omega : 0 < mult B k (v y)) with eq | ⟨i',j',hk,_,_⟩
    · obtain ⟨z,hz⟩ := (hv k).mp (eq.trans (cv y))
      exact nv z hz
    · obtain ⟨i₀,ei⟩ := G.leftOnto i'
      have mem : k ∈ (M.go (L.comp (.inl i₀))).members := by
        rw [G.leftEq,ei]
        exact (K.mem_comp _ _).mpr hk
      have src := M.initialSupport _ (L.left_initial i₀) k mem (r x) (by omega)
      have pred := (L.mem_comp _ _).mp src
      rw [cr] at pred
      have hii := Sum.inl.inj pred
      subst i₀
      obtain ⟨z,hz⟩ := (hs k).mp (hk.trans (congrArg Sum.inl ei.symm))
      exact ns z hz
  obtain ⟨_,_,se⟩ := BridgeProducts.shift_equivalence h
  exact left.symm.trans ((congrArg (fun Z => block Z r v) (Mat.ext (funext se.forward))).trans right)

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Dim Bridge BridgeTransport BridgeDecompose BridgeSum Components MultiBridgeImage

/-- All probing data for the intrinsic-tag reduction, with arbitrary
vertex order. The graph models and named embeddings are input data;
the inducing product is not required to respect these names. -/
structure ProbeTable {d e f : Nat} (C : Mat f f) (A : Mat d d) (B : Mat e e)
    (X : Option (Fin d × Fin d) → (Fin d × Fin d) → Mat d e) where
  model : Model (I:=Sum (Option (Fin d × Fin d)) (Fin d × Fin d))
               (J:=Sum (Fin d × Fin d) (Option (Fin d × Fin d))) C
  tags : model.joins = taggedJoin
  source : Option (Fin d × Fin d) → Fin d → Fin f
  sink : (Fin d × Fin d) → Fin e → Fin f
  sourceInj : ∀ i, Function.Injective (source i)
  sinkInj : ∀ j, Function.Injective (sink j)
  sourceColor : ∀ i k, model.color k = .inl (.inl i) ↔ ∃ z, source i z = k
  sinkColor : ∀ j k, model.color k = .inr (.inl j) ↔ ∃ z, sink j z = k
  sourceBlock : ∀ i, block C (source i) (source i) = A
  sinkBlock : ∀ j, block C (sink j) (sink j) = B
  bridgeBlock : ∀ i j, block C (source i) (sink j) = X i j

def probes {d : Nat} (i : Option (Fin d × Fin d)) (j : Fin d × Fin d) : Mat d d :=
  unit (i.getD j)

/-- Any product between two such unmarked graphs realizes the assigned
dimension action, provided only that the leaf tags are distinct and
agree on both graphs. Exact local bridge identities are extracted
from the actual product, rather than assumed. -/
theorem probes_necessary {d e f g : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m k : Nat} {U : Iso A B}
    {C : Mat f f} {C' : Mat g g}
    (P : ProbeTable C A A probes)
    (Q : ProbeTable C' A B (fun i j => (probes i j).thenM R))
    (scoreI : Option (Fin d × Fin d) → Int) (scoreJ : Fin d × Fin d → Int)
    (injI : Function.Injective scoreI) (injJ : Function.Injective scoreJ)
    (il : ∀ i, tr (P.model.comp (.inr (.inr i))).matrix = scoreI i)
    (ir : ∀ i, tr (Q.model.comp (.inr (.inr i))).matrix = scoreI i)
    (jl : ∀ j, tr (P.model.comp (.inl (.inr j))).matrix = scoreJ j)
    (jr : ∀ j, tr (Q.model.comp (.inl (.inr j))).matrix = scoreJ j)
    (ha : 0 < d) (se : SE A B R S m) (rep : Represents U.act R k)
    (strong : Strong C C') : Path A B U.act := by
  obtain ⟨W,h⟩ := strong.product
  obtain ⟨M⟩ := matching P.model.shape Q.model.shape h
  obtain ⟨G⟩ := labels P.model Q.model M
  obtain ⟨sf,tf⟩ := G.fixed_tags P.tags Q.tags scoreI scoreJ injI injJ il ir jl jr
  let D (i : Option (Fin d × Fin d)) := block W (P.source i) (Q.source i)
  let E (j : Fin d × Fin d) := block W (P.sink j) (Q.sink j)
  let T (i : Option (Fin d × Fin d)) (j : Fin d × Fin d) := block W (P.source i) (Q.sink j)
  have pd (i) : Product A A (D i) := by
    have how := matched_product M (P.model.comp (.inl (.inl i)))
      (P.sourceInj i) (Q.sourceInj i)
      (fun z => (P.model.mem_comp _ _).trans (P.sourceColor i z))
      (fun z => by rw [G.leftEq,sf]; exact (Q.model.mem_comp _ _).trans (Q.sourceColor i z))
    simpa only [P.sourceBlock,Q.sourceBlock,D] using how
  have pe (j) : Product A B (E j) := by
    have how := matched_product M (P.model.comp (.inr (.inl j)))
      (P.sinkInj j) (Q.sinkInj j)
      (fun z => (P.model.mem_comp _ _).trans (P.sinkColor j z))
      (fun z => by rw [G.rightEq,tf]; exact (Q.model.mem_comp _ _).trans (Q.sinkColor j z))
    simpa only [P.sinkBlock,Q.sinkBlock,E] using how
  have eq (i) (j) :
      plus (A.thenM (T i j)) ((probes i j).thenM (E j)) =
        plus ((D i).thenM ((probes i j).thenM R)) ((T i j).thenM B) := by
    have how := offdiag G h (.inl i) (.inl j)
      (P.sourceInj i) (P.sinkInj j) (Q.sourceInj i) (Q.sinkInj j)
      (P.sourceColor i) (P.sinkColor j)
      (fun z => by rw [sf]; exact Q.sourceColor i z)
      (fun z => by rw [tf]; exact Q.sinkColor j z)
    simpa only [P.sourceBlock,P.bridgeBlock,Q.bridgeBlock,Q.sinkBlock,D,E,T] using how
  exact realized ha se rep (pd none) pe (fun j => eq none j) (fun u j => eq (some u) j)

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage

def constant (d e c : Nat) : Mat d e :=
  Mat.fromRows (fun _ _ => c) (by intro i j; exact Int.natCast_nonneg c)

private theorem sum_const_nat {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem sum_const_int {α : Type} (l : List α) (c : Int) :
    (l.map (fun _ => c)).sum = (l.length : Int)*c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih,Int.add_mul,Int.add_comm]
@[simp] theorem constant_mult (d e c : Nat) (i : Fin d) (j : Fin e) :
    mult (constant d e c) i j = c := by
  apply Int.natCast_inj.mp
  rw [mult_cast,constant,Mat.fromRows_unit]

theorem constant_mul (d e f c k : Nat) : (constant d e c).thenM (constant e f k) =
    constant d f (e*(c*k)) := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [←mult_cast,←mult_cast,mul_sum,constant_mult]
  simp [sum_const_nat]

theorem constant_primitive {d c : Nat} (hd : 0 < d) (hc : 0 < c) : Primitive (constant d d c) := by
  refine ⟨hd,1,by omega,?_⟩
  intro i j
  change (constant d d c (unitVec i) j) > 0
  rw [←mult_cast,constant_mult]
  omega

theorem constant_positive {d e c : Nat} (hd : 0 < d) (he : 0 < e) (hc : 0 < c) :
    BridgeGrowth.PositiveEntry (constant d e c) := ⟨⟨0,hd⟩,⟨0,he⟩,by simpa⟩

theorem unit_positive {d e : Nat} (u : Fin d × Fin e) : BridgeGrowth.PositiveEntry (unit u) := by
  refine ⟨u.1,u.2,?_⟩
  have h := val_unit u u
  rw [if_pos rfl,val,←mult_cast] at h
  omega

theorem zero_not_positive (d e : Nat) : ¬ BridgeGrowth.PositiveEntry (zero d e) := by
  rintro ⟨i,j,h⟩
  simp [mult,zero] at h

theorem constant_trace (d c : Nat) : tr (constant d d c) = (d : Int)*c := by
  rw [tr_eq]
  have eq (i : Fin d) : val (constant d d c) (i,i) = c := by
    rw [val,←mult_cast,constant_mult]
  rw [List.map_congr_left (fun i _ => eq i)]
  simp [sum_const_int]

/-- Diagonal transport of every bridge at once, with exact finite grids. -/
theorem table_transport {n m d e f : Nat} (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    {Q : Fin m → Mat e e} {Q' : Fin m → Mat f f} {J : Fin m → Mat e f}
    (h : Product (diagonal Q) (diagonal Q') (diagonal J)) :
    Strong (table P X Q) (table P (fun i j => (X i j).thenM (J j)) Q') := by
  unfold table
  rw [←grid_mul_diagonal]
  exact BridgeProducts.right h _ _

theorem table_se {n m d e f : Nat} (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    {Q : Fin m → Mat e e} {Q' : Fin m → Mat f f}
    {J : Fin m → Mat e f} {K : Fin m → Mat f e} {l : Nat}
    (h : SE (diagonal Q) (diagonal Q') (diagonal J) (diagonal K) l) :
    ∃ R S, SE (table P X Q) (table P (fun i j => (X i j).thenM (J j)) Q') R S l := by
  unfold table
  rw [←grid_mul_diagonal]
  exact ⟨_,_,grouped_shift_equivalence _ _ h⟩

theorem diagonal_se {n d e : Nat} {Q : Fin n → Mat d d} {Q' : Fin n → Mat e e}
    {J : Fin n → Mat d e} {K : Fin n → Mat e d} {l : Nat}
    (h : ∀ i, SE (Q i) (Q' i) (J i) (K i) l) :
    SE (diagonal Q) (diagonal Q') (diagonal J) (diagonal K) l := by
  have fw : (diagonal Q).thenM (diagonal J) = (diagonal J).thenM (diagonal Q') := by
    rw [diagonal_mul,diagonal_mul]
    congr 1; funext i; exact Mat.ext (funext (h i).forward)
  have bw : (diagonal Q').thenM (diagonal K) = (diagonal K).thenM (diagonal Q) := by
    rw [diagonal_mul,diagonal_mul]
    congr 1; funext i; exact Mat.ext (funext (h i).backward)
  have rs : (diagonal J).thenM (diagonal K) = (diagonal Q).pow l := by
    rw [diagonal_mul,diagonal_pow]
    congr 1; funext i; exact Mat.ext (funext (h i).rs)
  have sr : (diagonal K).thenM (diagonal J) = (diagonal Q').pow l := by
    rw [diagonal_mul,diagonal_pow]
    congr 1; funext i; exact Mat.ext (funext (h i).sr)
  exact ⟨fun x => congrArg (fun M => M x) fw,fun x => congrArg (fun M => M x) bw,
    fun x => congrArg (fun M => M x) rs,fun x => congrArg (fun M => M x) sr⟩

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly

structure Index (n : Nat) (T : Type) where
  read : Fin n → T
  write : T → Fin n
  read_write : ∀ t, read (write t) = t
  write_read : ∀ i, write (read i) = i

namespace Index

def pair (d : Nat) : Index (d*d) (Fin d × Fin d) :=
  ⟨fun k => (row k,col k),fun u => ix u.1 u.2,
    fun u => by simp, ix_row_col⟩

def opt {n : Nat} {T : Type} (P : Index n T) : Index (n+1) (Option T) where
  read := Fin.cases none (some ∘ P.read)
  write := fun | none => 0 | some u => (P.write u).succ
  read_write := by intro u; cases u <;> simp [P.read_write]
  write_read := by intro i; cases i using Fin.cases <;> simp [P.write_read]

def sum {n m : Nat} {T U : Type} (P : Index n T) (Q : Index m U) :
    Index (n+m) (Sum T U) where
  read := Fin.addCases (Sum.inl ∘ P.read) (Sum.inr ∘ Q.read)
  write := fun | .inl t => (P.write t).castAdd m | .inr u => (Q.write u).natAdd n
  read_write := by intro u; cases u <;> simp [P.read_write,Q.read_write]
  write_read := by intro i; cases i using Fin.addCases <;> simp [P.write_read,Q.write_read]

theorem write_inj {n : Nat} {T : Type} (P : Index n T) : Function.Injective P.write := by
  intro a b h
  simpa only [P.read_write] using congrArg P.read h

theorem read_inj {n : Nat} {T : Type} (P : Index n T) : Function.Injective P.read := by
  intro a b h
  simpa only [P.write_read] using congrArg P.write h

end Index

namespace Model
variable {n m f : Nat} {I J : Type} {C : Mat f f}

/-- Transport the intrinsic-component model along any renumbering of
source and sink labels. -/
def relabel (L : Model (I:=Fin n) (J:=Fin m) C) (P : Index n I) (Q : Index m J) :
    Model (I:=I) (J:=J) C where
  color := fun k => match L.color k with
    | .inl i => .inl (P.read i)
    | .inr j => .inr (Q.read j)
  joins i j := L.joins (P.write i) (Q.write j)
  onto := by
    intro u
    cases u with
    | inl i =>
      obtain ⟨k,hk⟩ := L.onto (.inl (P.write i))
      exact ⟨k,by simp only [hk,P.read_write]⟩
    | inr j =>
      obtain ⟨k,hk⟩ := L.onto (.inr (Q.write j))
      exact ⟨k,by simp only [hk,Q.read_write]⟩
  within := by
    intro x y g
    apply L.within
    cases hx : L.color x <;> cases hy : L.color y <;> rw [hx,hy] at g
    · exact congrArg Sum.inl (P.read_inj (Sum.inl.inj g))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Q.read_inj (Sum.inr.inj g))
  allowed := by
    intro x y h
    rcases L.allowed x y h with g | ⟨i,j,hx,hy,hh⟩
    · exact .inl (by rw [g])
    · exact .inr ⟨P.read i,Q.read j,by rw [hx],by rw [hy],
        by rw [P.write_read,Q.write_read]; exact hh⟩
  bridge := by
    intro i j h
    obtain ⟨x,y,hx,hy,hh⟩ := L.bridge _ _ h
    exact ⟨x,y,by simp only [hx,P.read_write],by simp only [hy,Q.read_write],hh⟩
  out := by
    intro i
    obtain ⟨j,hj⟩ := L.out (P.write i)
    exact ⟨Q.read j,by rw [Q.write_read]; exact hj⟩
  incoming := by
    intro j
    obtain ⟨i,hi⟩ := L.incoming (Q.write j)
    exact ⟨P.read i,by rw [P.write_read]; exact hi⟩

end Model
end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage Components

theorem component_trace {d e : Nat} {A : Mat d d} (C : Component A)
    {r : Fin e → Fin d} (inj : Function.Injective r)
    (onto : ∀ i, i ∈ C.members ↔ ∃ z, r z = i) :
    tr C.matrix = tr (block A r r) := by
  let l := (List.finRange e).map r
  have nd : l.Nodup := List.pairwise_map.mpr ((finRange_nodup e).imp fun e h => e (inj h))
  have mem (i : Fin d) : i ∈ C.members ↔ i ∈ l := by
    rw [onto,List.mem_map]
    simp
  have perm : C.members.Perm l := by
    apply List.perm_iff_count.mpr
    intro k
    simp only [C.nodup.count,nd.count,mem]
  have lhs (k : Fin C.members.length) :
      val C.matrix (k,k) = val A (C.members.get k,C.members.get k) := by
    rw [val,val,←mult_cast,←mult_cast,C.mult_matrix]
  rw [tr_eq,tr_eq,List.map_congr_left (fun k _ => lhs k)]
  simp only [val_block]
  let F (i : Fin d) := val A (i,i)
  have he : (List.finRange C.members.length).map C.members.get = C.members := by
    apply List.ext_get
    · simp
    · intro n h h'
      simp
  have ee : ((List.finRange C.members.length).map fun k => F (C.members.get k)) = C.members.map F := by
    change (List.finRange C.members.length).map (F ∘ C.members.get) = _
    rw [←List.map_map]; exact congrArg (List.map F) he
  change ((List.finRange C.members.length).map fun k => F (C.members.get k)).sum =
    ((List.finRange e).map fun k => F (r k)).sum
  rw [ee,sum_perm_int (perm.map F)]
  simp [l,List.map_map,Function.comp_def]

theorem color_sx_iff {n m d e : Nat} (i : Fin n) (k : Fin (n*d+m*e)) :
    color n m d e k = .inl i ↔ ∃ z, sx (m:=m) (e:=e) i z = k := by
  constructor
  · intro h
    cases k using Fin.addCases with
    | left k =>
      have eq : row k = i := by simpa [color] using h
      exact ⟨col k,by simp [sx,←eq,ix_row_col]⟩
    | right k => simp [color] at h
  · rintro ⟨z,rfl⟩; exact color_sx i z

theorem color_tx_iff {n m d e : Nat} (i : Fin m) (k : Fin (n*d+m*e)) :
    color n m d e k = .inr i ↔ ∃ z, tx (n:=n) (d:=d) i z = k := by
  constructor
  · intro h
    cases k using Fin.addCases with
    | left k => simp [color] at h
    | right k =>
      have eq : row k = i := by simpa [color] using h
      exact ⟨col k,by simp [tx,←eq,ix_row_col]⟩
  · rintro ⟨z,rfl⟩; exact color_tx i z

theorem block_ss {n m d e : Nat} (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i : Fin n) :
    block (table P X Q) (sx i) (sx i) = P i := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro u
  funext v
  rw [←mult_cast,←mult_cast,block_mult,ss_entry,if_pos rfl]

theorem block_tt {n m d e : Nat} (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i : Fin m) :
    block (table P X Q) (tx i) (tx i) = Q i := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro u
  funext v
  rw [←mult_cast,←mult_cast,block_mult,tt_entry,if_pos rfl]

theorem block_st {n m d e : Nat} (P : Fin n → Mat d d) (X : Fin n → Fin m → Mat d e)
    (Q : Fin m → Mat e e) (i : Fin n) (j : Fin m) :
    block (table P X Q) (sx i) (tx j) = X i j := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro u
  funext v
  rw [←mult_cast,←mult_cast,block_mult,st_entry]

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage Components

abbrev Core (d : Nat) := Fin d × Fin d
abbrev Left (d : Nat) := Sum (Option (Core d)) (Core d)
abbrev Right (d : Nat) := Sum (Core d) (Option (Core d))
abbrev ns (d : Nat) := (d*d+1)+d*d
abbrev nt (d : Nat) := d*d+(d*d+1)

def leftIndex (d : Nat) : Index (ns d) (Left d) := (Index.pair d).opt.sum (Index.pair d)
def rightIndex (d : Nat) : Index (nt d) (Right d) := (Index.pair d).sum (Index.pair d).opt

/-- An explicit relabeled table supplies the concrete embeddings.
The edge positivity criterion is the sole remaining combinatorial
hypothesis; it is checked for the constant/unit families below. -/
def probeModel {d e : Nat} {P : Fin (ns d) → Mat d d} {Q : Fin (nt d) → Mat e e}
    {X : Fin (ns d) → Fin (nt d) → Mat d e}
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, Primitive (P i)) (hq : ∀ j, Primitive (Q j))
    (tag : ∀ i j, BridgeGrowth.PositiveEntry (X i j) ↔
      taggedJoin ((leftIndex d).read i) ((rightIndex d).read j)) :
    Model (I:=Left d) (J:=Right d) (table P X Q) := by
  let L := leftIndex d
  let K := rightIndex d
  let u : Core d := (⟨0,hd⟩,⟨0,hd⟩)
  have out (i : Fin (ns d)) : ∃ j, BridgeGrowth.PositiveEntry (X i j) := by
    cases h : L.read i with
    | inl a => exact ⟨K.write (.inl u),(tag _ _).mpr (by rw [show (leftIndex d).read i = .inl a from h]; simp [K,Index.read_write,taggedJoin])⟩
    | inr b => exact ⟨K.write (.inl b),(tag _ _).mpr (by rw [show (leftIndex d).read i = .inr b from h]; simp [K,Index.read_write,taggedJoin])⟩
  have inc (j : Fin (nt d)) : ∃ i, BridgeGrowth.PositiveEntry (X i j) := by
    cases h : K.read j with
    | inl b => exact ⟨L.write (.inl none),(tag _ _).mpr (by rw [show (rightIndex d).read j = .inl b from h]; simp [L,Index.read_write,taggedJoin])⟩
    | inr a => exact ⟨L.write (.inl a),(tag _ _).mpr (by rw [show (rightIndex d).read j = .inr a from h]; simp [L,Index.read_write,taggedJoin])⟩
  exact (table_model hd he hp hq out inc).relabel L K

theorem probeModel_tags {d e : Nat} {P : Fin (ns d) → Mat d d} {Q : Fin (nt d) → Mat e e}
    {X : Fin (ns d) → Fin (nt d) → Mat d e} (hd) (he) (hp) (hq) (tag) :
    (probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag).joins = taggedJoin := by
  funext i j
  apply propext
  change BridgeGrowth.PositiveEntry (X ((leftIndex d).write i) ((rightIndex d).write j)) ↔ taggedJoin i j
  simpa only [Index.read_write] using tag ((leftIndex d).write i) ((rightIndex d).write j)

theorem probeModel_left {d e : Nat} {P : Fin (ns d) → Mat d d} {Q : Fin (nt d) → Mat e e}
    {X : Fin (ns d) → Fin (nt d) → Mat d e} (hd) (he) (hp) (hq) (tag) (i : Left d) (z) :
    (probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag).color z = .inl i ↔
      ∃ k, sx ((leftIndex d).write i) k = z := by
  rw [←color_sx_iff]
  simp only [probeModel,Model.relabel,table_model]
  cases h : color (ns d) (nt d) d e z with
  | inl a =>
    simp only [Sum.inl.injEq]
    exact ⟨fun h => by rw [←h,Index.write_read],
      fun h => by rw [h,Index.read_write]⟩
  | inr b => simp

theorem probeModel_right {d e : Nat} {P : Fin (ns d) → Mat d d} {Q : Fin (nt d) → Mat e e}
    {X : Fin (ns d) → Fin (nt d) → Mat d e} (hd) (he) (hp) (hq) (tag) (j : Right d) (z) :
    (probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag).color z = .inr j ↔
      ∃ k, tx ((rightIndex d).write j) k = z := by
  rw [←color_tx_iff]
  simp only [probeModel,Model.relabel,table_model]
  cases h : color (ns d) (nt d) d e z with
  | inr a =>
    simp only [Sum.inr.injEq]
    exact ⟨fun h => by rw [←h,Index.write_read],
      fun h => by rw [h,Index.read_write]⟩
  | inl b => simp

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage Components Dim

def scoreSource {d : Nat} (i : Option (Core d)) : Nat := ((Index.pair d).opt.write i).val+1
def scoreSink {d : Nat} (j : Core d) : Nat := ((Index.pair d).write j).val+1

theorem scoreSource_inj {d : Nat} : Function.Injective (@scoreSource d) := by
  intro i j h
  apply Index.write_inj (Index.pair d).opt
  apply Fin.ext
  exact Nat.add_right_cancel h

theorem scoreSink_inj {d : Nat} : Function.Injective (@scoreSink d) := by
  intro i j h
  apply Index.write_inj (Index.pair d)
  apply Fin.ext
  exact Nat.add_right_cancel h

def srcFamily {d : Nat} (A : Mat d d) (i : Fin (ns d)) : Mat d d :=
  match (leftIndex d).read i with
  | .inl _ => A
  | .inr j => constant d d (scoreSink j)

def snkFamily {d e : Nat} (A : Mat e e) (other : Nat) (j : Fin (nt d)) : Mat e e :=
  match (rightIndex d).read j with
  | .inl _ => A
  | .inr i => constant e e (other * scoreSource i)

def factors {d e : Nat} (R : Mat d e) (j : Fin (nt d)) : Mat d e :=
  match (rightIndex d).read j with
  | .inl _ => R
  | .inr i => constant d e (scoreSource i)

def tagBridge {d : Nat} (i : Left d) (j : Right d) : Mat d d :=
  match i,j with
  | .inl i, .inl j => probes i j
  | .inl i, .inr k => if i = k then constant d d 1 else zero d d
  | .inr j, .inl k => if j = k then constant d d 1 else zero d d
  | .inr _, .inr _ => zero d d

def bridges (d : Nat) (i : Fin (ns d)) (j : Fin (nt d)) : Mat d d :=
  tagBridge ((leftIndex d).read i) ((rightIndex d).read j)

theorem tagBridge_pos {d : Nat} (hd : 0 < d) (i : Left d) (j : Right d) :
    BridgeGrowth.PositiveEntry (tagBridge i j) ↔ taggedJoin i j := by
  cases i <;> cases j <;> simp only [tagBridge,taggedJoin]
  · exact ⟨fun _ => trivial,fun _ => unit_positive _⟩
  · split <;> simp_all [constant_positive hd hd (by omega : 0 < 1),zero_not_positive]
  · split <;> simp_all [constant_positive hd hd (by omega : 0 < 1),zero_not_positive]
  · simp [zero_not_positive]

theorem transported_pos {d e : Nat} {X : Mat d d} {R : Mat d e}
    (h : ∀ i, ∃ j, 0 < mult R i j) :
    BridgeGrowth.PositiveEntry (X.thenM R) ↔ BridgeGrowth.PositiveEntry X := by
  constructor
  · rintro ⟨i,j,hij⟩
    obtain ⟨k,hk,_⟩ := split_pos hij
    exact ⟨i,k,hk⟩
  · rintro ⟨i,k,hik⟩
    obtain ⟨j,hj⟩ := h k
    exact ⟨i,j,then_pos hik hj⟩

theorem srcFamily_primitive {d : Nat} {A : Mat d d} (ha : Primitive A) :
    ∀ i, Primitive (srcFamily A i) := by
  intro i; unfold srcFamily; split
  · exact ha
  · exact constant_primitive ha.1 (by unfold scoreSink; omega)

theorem snkFamily_primitive {d e : Nat} {B : Mat e e} {n : Nat}
    (hb : Primitive B) (hn : 0 < n) :
    ∀ j : Fin (nt d), Primitive (snkFamily B n j) := by
  intro i; unfold snkFamily; split
  · exact hb
  · exact constant_primitive hb.1 (Nat.mul_pos hn (by unfold scoreSource; omega))

theorem factors_rows {d e : Nat} {R : Mat d e}
    (he : 0 < e) (hr : ∀ i, ∃ j, 0 < mult R i j) :
    ∀ j : Fin (nt d), ∀ i, ∃ k, 0 < mult (factors R j) i k := by
  intro j i
  unfold factors
  split
  · exact hr i
  · exact ⟨⟨0,he⟩,by rw [constant_mult]; unfold scoreSource; omega⟩

def oldGraph {d : Nat} (A : Mat d d) (e : Nat) :
    Mat (ns d*d+nt d*d) (ns d*d+nt d*d) :=
  table (srcFamily A) (bridges d) (snkFamily A e)

def newGraph {d e : Nat} (A : Mat d d) (B : Mat e e) (R : Mat d e) :
    Mat (ns d*d+nt d*e) (ns d*d+nt d*e) :=
  table (srcFamily A) (fun i j => (bridges d i j).thenM (factors R j)) (snkFamily B d)

/-- Generic concrete ProbeTable from a relabeled finite grid with
the specified principal blocks. All component hypotheses are now
checked by entries and primitive matrix blocks. -/
def concreteProbe {d e : Nat} (A : Mat d d) (B : Mat e e)
    (P : Fin (ns d) → Mat d d) (Q : Fin (nt d) → Mat e e)
    (X : Fin (ns d) → Fin (nt d) → Mat d e)
    (F : Option (Core d) → Core d → Mat d e)
    (ha : Primitive A) (hb : Primitive B)
    (hp : ∀ i, Primitive (P i)) (hq : ∀ j, Primitive (Q j))
    (tag : ∀ i j, BridgeGrowth.PositiveEntry (X i j) ↔
      taggedJoin ((leftIndex d).read i) ((rightIndex d).read j))
    (p : ∀ i, P ((leftIndex d).write (.inl i)) = A)
    (q : ∀ j, Q ((rightIndex d).write (.inl j)) = B)
    (x : ∀ i j, X ((leftIndex d).write (.inl i)) ((rightIndex d).write (.inl j)) = F i j) :
    ProbeTable (table P X Q) A B F where
  model := probeModel ha.1 hb.1 hp hq tag
  tags := probeModel_tags _ _ _ _ _
  source i := sx ((leftIndex d).write (.inl i))
  sink j := tx ((rightIndex d).write (.inl j))
  sourceInj _ := sx_inj _
  sinkInj _ := tx_inj _
  sourceColor i z := probeModel_left _ _ _ _ _ (.inl i) z
  sinkColor j z := probeModel_right _ _ _ _ _ (.inl j) z
  sourceBlock i := (block_ss P X Q _).trans (p i)
  sinkBlock j := (block_tt P X Q _).trans (q j)
  bridgeBlock i j := (block_st P X Q _ _).trans (x i j)

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage Components Dim

def oldProbe {d : Nat} {A : Mat d d} (ha : Primitive A) {e : Nat} (he : 0 < e) :
    ProbeTable (oldGraph A e) A A probes :=
  concreteProbe A A (srcFamily A) (snkFamily A e) (bridges d) probes ha ha
    (srcFamily_primitive ha) (snkFamily_primitive ha he)
    (fun i j => tagBridge_pos ha.1 _ _)
    (fun i => by simp [srcFamily,Index.read_write])
    (fun j => by simp [snkFamily,Index.read_write])
    (fun i j => by simp [bridges,tagBridge,Index.read_write])

def newProbe {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}
    (ha : Primitive A) (hb : Primitive B) (h : ∀ i, ∃ j, 0 < mult R i j) :
    ProbeTable (newGraph A B R) A B (fun i j => (probes i j).thenM R) :=
  concreteProbe A B (srcFamily A) (snkFamily B d)
    (fun i j => (bridges d i j).thenM (factors R j)) _ ha hb
    (srcFamily_primitive ha) (snkFamily_primitive hb ha.1)
    (fun i j => (transported_pos (factors_rows hb.1 h j)).trans (tagBridge_pos ha.1 _ _))
    (fun i => by simp [srcFamily,Index.read_write])
    (fun j => by simp [snkFamily,Index.read_write])
    (fun i j => by simp [bridges,tagBridge,factors,Index.read_write])

theorem probeModel_left_trace {d e : Nat} {P : Fin (ns d) → Mat d d} {Q : Fin (nt d) → Mat e e}
    {X : Fin (ns d) → Fin (nt d) → Mat d e} (hd) (he) (hp) (hq) (tag) (i : Left d) :
    tr ((probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag).comp (.inl i)).matrix =
      tr (P ((leftIndex d).write i)) := by
  let L := probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag
  have g := component_trace (L.comp (.inl i)) (sx_inj ((leftIndex d).write i))
    (fun z => (L.mem_comp _ _).trans (probeModel_left hd he hp hq tag i z))
  rwa [block_ss] at g

theorem probeModel_right_trace {d e : Nat} {P : Fin (ns d) → Mat d d} {Q : Fin (nt d) → Mat e e}
    {X : Fin (ns d) → Fin (nt d) → Mat d e} (hd) (he) (hp) (hq) (tag) (j : Right d) :
    tr ((probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag).comp (.inr j)).matrix =
      tr (Q ((rightIndex d).write j)) := by
  let L := probeModel (P:=P) (Q:=Q) (X:=X) hd he hp hq tag
  have g := component_trace (L.comp (.inr j)) (tx_inj ((rightIndex d).write j))
    (fun z => (L.mem_comp _ _).trans (probeModel_right hd he hp hq tag j z))
  rwa [block_tt] at g

theorem encoded_necessary {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m k : Nat} {U : Iso A B}
    (ha : Primitive A) (hb : Primitive B) (se : SE A B R S m)
    (rep : Represents U.act R k)
    (h : Strong (oldGraph A e) (newGraph A B R)) : Path A B U.act := by
  let rpos := se_row se (fun i => primitive_reach ha i i)
  let P := oldProbe ha hb.1
  let Q := newProbe ha hb rpos
  apply probes_necessary P Q
    (fun i => ((d*e : Nat) : Int)*(scoreSource i : Int))
    (fun j => (d : Int)*(scoreSink j : Int)) _ _ _ _ _ _ ha.1 se rep h
  · intro i j g
    apply scoreSource_inj
    have ne : ((d*e : Nat) : Int) ≠ 0 := by
      exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos ha.1 hb.1))
    exact Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left ne g)
  · intro i j g
    apply scoreSink_inj
    exact Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt ha.1)) g)
  · intro i
    dsimp only [P,oldProbe,concreteProbe]
    rw [probeModel_right_trace,snkFamily,Index.read_write,constant_trace,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc]
  · intro i
    dsimp only [Q,newProbe,concreteProbe]
    rw [probeModel_right_trace,snkFamily,Index.read_write,constant_trace,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_left_comm (e : Int) (d : Int)]
  · intro j
    dsimp only [P,oldProbe,concreteProbe]
    rw [probeModel_left_trace,srcFamily,Index.read_write,constant_trace]
  · intro j
    dsimp only [Q,newProbe,concreteProbe]
    rw [probeModel_left_trace,srcFamily,Index.read_write,constant_trace]

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage Components Dim

def laterFactors {d e : Nat} (R : Mat d e) (B : Mat e e) (t : Nat)
    (j : Fin (nt d)) : Mat d e :=
  match (rightIndex d).read j with
  | .inl _ => R.thenM (B.pow t)
  | .inr i => constant d e (scoreSource i)

def clocks {d e : Nat} (B : Mat e e) (t : Nat) (j : Fin (nt d)) : Mat e e :=
  match (rightIndex d).read j with
  | .inl _ => B.pow t
  | .inr _ => Mat.id e

theorem leaf_step {d e : Nat} (i : Fin (d*d+1)) :
    SE (constant d d (e*(i.val+1))) (constant e e (d*(i.val+1)))
      (constant d e (i.val+1)) (constant e d 1) 1 := by
  apply elementary_of_factors
  · rw [constant_mul,Nat.mul_one]
  · rw [constant_mul,Nat.one_mul]

theorem later_product {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {t : Nat} (h : Product A B (R.thenM (B.pow t))) :
    Product (diagonal (snkFamily A e)) (diagonal (snkFamily B d)) (diagonal (laterFactors R B t)) := by
  have p := diagonal_repeat_product (n:=d*d) h
  have l : Product
      (diagonal (fun i : Fin (d*d+1) => constant d d (e*(i.val+1))))
      (diagonal (fun i : Fin (d*d+1) => constant e e (d*(i.val+1))))
      (diagonal (fun i : Fin (d*d+1) => constant d e (i.val+1))) :=
    .edge (diagonal_se leaf_step)
  have both := diagonal_split_product p l
  have fa : snkFamily A e = Fin.addCases (fun _ : Fin (d*d) => A)
      (fun i : Fin (d*d+1) => constant d d (e*(i.val+1))) := by
    funext j
    cases j using Fin.addCases <;> simp [snkFamily,rightIndex,Index.sum,scoreSource,Index.write_read]
  have fb : snkFamily B d = Fin.addCases (fun _ : Fin (d*d) => B)
      (fun i : Fin (d*d+1) => constant e e (d*(i.val+1))) := by
    funext j
    cases j using Fin.addCases <;> simp [snkFamily,rightIndex,Index.sum,scoreSource,Index.write_read]
  have fr : laterFactors R B t = Fin.addCases (fun _ : Fin (d*d) => R.thenM (B.pow t))
      (fun i : Fin (d*d+1) => constant d e (i.val+1)) := by
    funext j
    cases j using Fin.addCases <;> simp [laterFactors,rightIndex,Index.sum,scoreSource,Index.write_read]
  rwa [fa,fb,fr]

theorem clocks_product {d e : Nat} (B : Mat e e) (t : Nat) :
    Product (diagonal (snkFamily (d:=d) B d)) (diagonal (snkFamily (d:=d) B d))
      (diagonal (clocks (d:=d) B t)) := by
  have p := diagonal_repeat_product (n:=d*d) (Product.power B t)
  have l : Product (diagonal (fun i : Fin (d*d+1) => constant e e (d*(i.val+1))))
      (diagonal (fun i : Fin (d*d+1) => constant e e (d*(i.val+1))))
      (diagonal (fun _ : Fin (d*d+1) => Mat.id e)) := by rw [diagonal_id]; exact .nil _
  have both := diagonal_split_product p l
  have fb : snkFamily B d = Fin.addCases (fun _ : Fin (d*d) => B)
      (fun i : Fin (d*d+1) => constant e e (d*(i.val+1))) := by
    funext j
    cases j using Fin.addCases <;> simp [snkFamily,rightIndex,Index.sum,scoreSource,Index.write_read]
  have fc : clocks (d:=d) B t = Fin.addCases (fun _ : Fin (d*d) => B.pow t)
      (fun _ : Fin (d*d+1) => Mat.id e) := by
    funext j
    cases j using Fin.addCases <;> simp [clocks,rightIndex,Index.sum]
  rwa [fb,fc]

theorem encoded_sufficient {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {k : Nat} {U : Iso A B} (rep : Represents U.act R k)
    (h : Path A B U.act) : Strong (oldGraph A e) (newGraph A B R) := by
  obtain ⟨t,p⟩ := (path_iff_product rep).mp h
  have h₁ := table_transport (srcFamily A) (bridges d) (later_product p)
  have h₂ := table_transport (srcFamily A)
    (fun i j => (bridges d i j).thenM (factors R j)) (clocks_product (d:=d) B t)
  have eq (j : Fin (nt d)) : (factors R j).thenM (clocks B t j) = laterFactors R B t j := by
    unfold factors clocks laterFactors
    split <;> rfl
  have he : (fun i j => ((bridges d i j).thenM (factors R j)).thenM (clocks B t j)) =
      (fun i j => (bridges d i j).thenM (laterFactors R B t j)) := by
    funext i j
    change (bridges d i j).thenM ((factors R j).thenM (clocks B t j)) = _
    rw [eq]
  rw [he] at h₂
  exact h₁.trans h₂.symm

/-- Finite many-one reduction from specified dimension-action
realization to ordinary unmarked SSE of height-two graphs. -/
theorem encoded_iff {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m k : Nat} {U : Iso A B}
    (ha : Primitive A) (hb : Primitive B) (se : SE A B R S m)
    (rep : Represents U.act R k) :
    Strong (oldGraph A e) (newGraph A B R) ↔ Path A B U.act :=
  ⟨encoded_necessary ha hb se rep,encoded_sufficient rep⟩

end SFTDimension.MultiBridgeAssembly

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Bridge BridgeTransport BridgeDecompose BridgeSum MultiBridgeImage Components Dim

/-- Increase lag by padding only the reverse matrix. The forward
factor must remain exact in the graph encoding. -/
theorem se_padBack {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m : Nat} (h : SE A B R S m) (t : Nat) :
    SE A B R (S.thenM (A.pow t)) (m+t) := by
  constructor
  · exact h.forward
  · intro y
    change A.pow t (S (B y)) = A (A.pow t (S y))
    rw [h.backward,A.pow_turn]
  · intro x
    change A.pow t (S (R x)) = _
    rw [h.rs,A.pow_add]
  · intro y
    change R (A.pow t (S y)) = _
    rw [Dim.commute_pow R h.forward,h.sr,B.pow_add]

def reverseFactors {d e : Nat} (A : Mat d d) (S : Mat e d) (m : Nat)
    (j : Fin (nt d)) : Mat e d :=
  match (rightIndex d).read j with
  | .inl _ => S.thenM A
  | .inr i => (constant e d 1).thenM ((constant d d (e*scoreSource i)).pow m)

theorem encoded_shift_equivalent {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m : Nat} (se : SE A B R S m) :
    ∃ W V, SE (oldGraph A e) (newGraph A B R) W V (m+1) := by
  have g : ∀ j : Fin (nt d),
      SE (snkFamily A e j) (snkFamily B d j) (factors R j) (reverseFactors A S m j) (m+1) := by
    intro j
    unfold snkFamily factors reverseFactors
    split
    · exact se_padBack se 1
    · rename_i i eq
      have h : SE (constant d d (e*scoreSource i)) (constant e e (d*scoreSource i))
          (constant d e (scoreSource i)) (constant e d 1) 1 := by
        apply elementary_of_factors
        · rw [constant_mul,Nat.mul_one]
        · rw [constant_mul,Nat.one_mul]
      exact Nat.add_comm 1 m ▸ se_padBack h m
  exact table_se (srcFamily A) (bridges d) (diagonal_se g)

end SFTDimension.MultiBridgeAssembly

#print axioms SFTDimension.MultiBridgeAssembly.encoded_iff
#print axioms SFTDimension.MultiBridgeAssembly.encoded_shift_equivalent

namespace SFTDimension.MultiBridgeAssembly
open Bipartite Dim

/-- The reduction takes only the finite numeric SE presentation as
input; no infinite dimension-group isomorphism needs to be encoded. -/
theorem encoded_iff_map {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m : Nat}
    (ha : Primitive A) (hb : Primitive B) (se : SE A B R S m) :
    Strong (oldGraph A e) (newGraph A B R) ↔ Path A B (map R se.forward) := by
  let Z := SE.iso (k:=0) (l:=m) (show SE A B R S (0+m) by simpa using se)
  exact encoded_iff (U:=Z) ha hb se (map_rep R se.forward 0)

/-- Both encoded graphs have height two and no nonrecurrent vertex. -/
theorem encoded_shapes {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m : Nat}
    (ha : Primitive A) (hb : Primitive B) (se : SE A B R S m) :
    Shape (oldGraph A e) ∧ Shape (newGraph A B R) :=
  ⟨(oldProbe ha hb.1).model.shape,
   (newProbe ha hb (MultiBridgeImage.se_row se fun i => primitive_reach ha i i)).model.shape⟩

/-- An effective decider for this restricted reducible SSE class would
yield an effective decider of specified mixing dimension-map realization. -/
def encoded_decide {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} {m : Nat}
    (ha : Primitive A) (hb : Primitive B) (se : SE A B R S m)
    (dec : Decidable (Strong (oldGraph A e) (newGraph A B R))) :
    Decidable (Path A B (map R se.forward)) :=
  @decidable_of_iff _ _ (encoded_iff_map ha hb se) dec

end SFTDimension.MultiBridgeAssembly

#print axioms SFTDimension.MultiBridgeAssembly.encoded_iff_map
#print axioms SFTDimension.MultiBridgeAssembly.encoded_shapes
#print axioms SFTDimension.MultiBridgeAssembly.encoded_decide
