import SFTDimension.LoopTracking

/-! Exact loop shortening with prefix budgets instead of word-length
budgets. The mesh sides can be arbitrarily long words provided that
their cut walks are bounded. The face correction is charged for its
four sides, not for the number of roots in them. -/
namespace SFTDimension.PrefixBufferedMesh
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
variable {A G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C : Control G} {atom : G→Prop} {ρ : A→G} {τ : Nat→A→G}
  {k n m i j : Nat}
set_option linter.unusedSectionVars false

def CutWalk (C : Control G) (atom : G→Prop) (τ : Nat→A→G) (k : Nat) (w : Word A) : Prop :=
  Late (fun N=>Walk atom (C.ball k) 1 (cuts τ w N))

def Edge (C : Control G) (atom : G→Prop) (τ : Nat→A→G) (k : Nat) (w : Word A) : Prop :=
  CutWalk C atom τ k w ∧ CutWalk C atom τ k (rev w)

theorem CutWalk.weaken {w : Word A} (h : CutWalk C atom τ i w) (le : i≤j) :
    CutWalk C atom τ j w :=
  h.imp (fun _ q=>q.weaken (fun _ e=>C.mono le e))

theorem CutWalk.mul {u v : Word A} (h : CutWalk C atom τ i u) (g : CutWalk C atom τ j v) :
    CutWalk C atom τ (i+j) (u++v) := by
  apply (h.both g).imp
  intro N e
  have p := e.1.weaken (fun _ f=>C.mono (Nat.le_add_right i j) f)
  have q := e.2.insert (C:=C) (i:=i) e.1.end_ok
  change Walk atom (C.ball (i+j)) 1 (cuts τ (u++v) N)
  rw [cuts,read_append]
  exact p.trans q

theorem Edge.nil : Edge C atom τ k [] := by
  constructor
  all_goals exact ⟨0,fun _ _=>.stay (C.mono (Nat.zero_le k) C.one)⟩

theorem Edge.weaken {w : Word A} (h : Edge C atom τ i w) (le : i≤j) :
    Edge C atom τ j w := ⟨h.1.weaken le,h.2.weaken le⟩

theorem Edge.mul {u v : Word A} (h : Edge C atom τ i u) (g : Edge C atom τ j v) :
    Edge C atom τ (i+j) (u++v) := by
  refine ⟨h.1.mul g.1,?_⟩
  have e : rev (u++v)=rev v++rev u := by simp [rev]
  rw [e,Nat.add_comm]
  exact g.2.mul h.2

theorem Good.weaken (h : Good C atom i (f:=f)) (le : i≤j) :
    Good C atom j f :=
  ⟨h.1,fun u t=>(h.2 u t).imp (fun _ q=>q.weaken (fun _ e=>C.mono le e))⟩

/-- Each local replacement traverses two bounded words with equal
formal evaluation. This is stronger than just an algebraic word
equality, but imposes no length bound. -/
inductive Deform (C : Control G) (atom : G→Prop) (ρ : A→G) (τ : Nat→A→G)
    (k : Nat) : Word A→Word A→Prop where
  | refl (u : Word A) : Deform C atom ρ τ k u u
  | localEq (p s : Word A) {u v : Word A}
      (hu : Edge C atom τ k u) (hv : Edge C atom τ k v)
      (eq : read ρ u=read ρ v) :
      Deform C atom ρ τ k (p++(u++s)) (p++(v++s))
  | trans {x y z : Word A} :
      Deform C atom ρ τ k x y → Deform C atom ρ τ k y z →
      Deform C atom ρ τ k x z

theorem Deform.pre {x y : Word A} (d : Deform C atom ρ τ k x y) (l : Word A) :
    Deform C atom ρ τ k (l++x) (l++y) := by
  induction d with
  | refl => exact .refl _
  | localEq p s h v e => simpa only [List.append_assoc] using
      (Deform.localEq (k:=k) (l++p) s h v e)
  | trans _ _ i j => exact i.trans j

/-- Replacement loop: v·u^{-1} is small by the concatenation of the
two local cut walks. Its prefix need not be small. The commutator
estimate handles this prefix without conjugation invariance. -/
theorem Deform.transfer
    (conv : ∀ a,C.lim (fun N=>τ N a) (ρ a))
    (comm : ∀ p v : Word A, read ρ v=1 →
      Late (fun N=>Walk atom (C.ball j) 1
          (LayerSymbol.bracket (cuts τ p N) (cuts τ v N))))
    {x y : Word A} (d : Deform C atom ρ τ k x y)
    (h : Good C atom (max (1+(k+k)) (1+j)) (cuts τ x)) :
    Good C atom (max (1+(k+k)) (1+j)) (cuts τ y) := by
  induction d with
  | refl => exact h
  | localEq p s hu hv eq =>
    rename_i u v
    let body := v++rev u
    have bodyeq : read ρ body=1 := by
      unfold body; rw [read_append,read_rev,eq,right_inv]
    have lim := approx C conv body
    rw [bodyeq] at lim
    have bw := good_of_small lim (hv.1.mul hu.2)
    have bw' := Good.weaken bw (Nat.le_max_left (1+(k+k)) (1+j))
    have cw := comm p body bodyeq
    have cl := C.times (C.times (C.times (approx C conv p) lim)
      (C.inverse (approx C conv p))) (C.inverse lim)
    rw [mul_one,right_inv,←inv_unique (one_mul (1:G)),mul_one] at cl
    have cb := good_of_small cl cw
    have cb' := Good.weaken cb (Nat.le_max_right (1+(k+k)) (1+j))
    have both := cb'.mul bw'
    have h' := both.mul h
    have e : (fun N=>((LayerSymbol.bracket (cuts τ p N) (cuts τ body N)) * cuts τ body N) *
        cuts τ (p++(u++s)) N)=cuts τ (p++(v++s)) := by
      funext N
      simp only [cuts,read_append,LayerSymbol.bracket]
      simp only [assoc,left_inv,one_mul,
        ←assoc (read (τ N) p)⁻¹ (read (τ N) p),left_inv,one_mul]
      simp only [body,read_append,read_rev,assoc,
        ←assoc (read (τ N) u)⁻¹ (read (τ N) u),left_inv,one_mul]
    change Good C atom (max (1+(k+k)) (1+j)) (fun N=>
      (LayerSymbol.bracket (cuts τ p N) (cuts τ body N) * cuts τ body N) * cuts τ (p++(u++s)) N) at h'
    rwa [e] at h'
  | trans _ _ ihp ihq => exact ihq (ihp h)

/-- The extra square-root correction bound is independent of the
number of faces and the lengths of sides. -/
theorem Deform.closed
    (conv : ∀ a,C.lim (fun N=>τ N a) (ρ a))
    (comm : ∀ p v : Word A, read ρ v=1 →
        Late (fun N=>Walk atom (C.ball j) 1
          (LayerSymbol.bracket (cuts τ p N) (cuts τ v N))))
    {w : Word A} (d : Deform C atom ρ τ k [] w) :
    Good C atom (max (1+(k+k)) (1+j)) (cuts τ w) := by
  have h : Good C atom (max (1+(k+k)) (1+j)) (cuts τ []) := by
    refine ⟨C.const 1,fun u t=>(C.small t).imp ?_⟩
    intro N e
    change Walk atom _ (u N) (u N * 1)
    rw [mul_one]
    exact .stay (C.mono (by omega) e)
  exact d.transfer conv comm h

def Row (C : Control G) (atom : G→Prop) (ρ : A→G) (τ : Nat→A→G) (k n : Nat) (v : Nat → G) (w : Nat → Word A) :=
  ∀ i, i < n → Edge C atom τ k (w i) ∧ v i * read ρ (w i) = v (i+1)

def Cross (C : Control G) (atom : G→Prop) (ρ : A→G) (τ : Nat→A→G) (k n : Nat) (v u : Nat → G) :=
  ∀ i, 0 < i → i < n → ∃ c : Word A, Edge C atom τ k c ∧ v i * read ρ c = u (i+1)

variable {u v : Nat → G} {f g : Nat → Word A}

/-- The first edge of the unswept suffix starts on the new row and
finishes on the old row. Only the next diagonal needs to be chosen. -/
private theorem leftCancel {x y z : G} (h : x*y=x*z) : y=z := by
  have t := congrArg (fun u=>x⁻¹*u) h
  simp only [←assoc,left_inv,one_mul] at t
  exact t

private theorem sweep (old : Row C atom ρ τ k n u f) (new : Row C atom ρ τ k n v g)
    (last : u n = v n) (mix : Cross C atom ρ τ k n v u)
    (z i : Nat) (len : i+z+1=n) (c : Word A) (small : Edge C atom τ k c)
    (join : v i * read ρ c = u (i+1)) :
    Deform C atom ρ τ (k+k) (c ++ route f (i+1) z) (route g i (z+1)) := by
  induction z generalizing i c with
  | zero =>
    obtain ⟨l,e⟩ := new i (by omega)
    have h : read ρ c = read ρ (g i) := by
      apply leftCancel (x:=v i)
      rw [join,e,show i+1=n by omega,last]
    exact .localEq [] [] (small.weaken (by omega)) (l.weaken (by omega)) h
  | succ z ih =>
    obtain ⟨a,p⟩ := old (i+1) (by omega)
    obtain ⟨b,r⟩ := new i (by omega)
    obtain ⟨d,l,q⟩ := mix (i+1) (by omega) (by omega)
    have e : read ρ (c ++ f (i+1)) = read ρ (g i ++ d) := by
      apply leftCancel (x:=v i)
      rw [read_append,read_append,←assoc,join,p,←assoc,r,q]
    have first := Deform.localEq (k:=k+k) [] (route f (i+2) z)
      (small.mul a) (b.mul l) e
    simp only [List.nil_append,List.append_assoc] at first
    have tail := (ih (i+1) (by omega) d l q).pre (g i)
    exact first.trans tail

theorem strip (old : Row C atom ρ τ k n u f) (new : Row C atom ρ τ k n v g)
    (start : u 0 = v 0) (last : u n = v n) (mix : Cross C atom ρ τ k n v u) :
    Deform C atom ρ τ (k+k) (route f 0 n) (route g 0 n) := by
  cases n with
  | zero => exact .refl _
  | succ n =>
    obtain ⟨a,e⟩ := old 0 (by omega)
    rw [start] at e
    exact sweep old new last mix n 0 (by omega) (f 0) a e

/-- The nonzero rows can be chosen independently, in any manner. -/
theorem mesh {V : Nat → Nat → G} {w : Nat → Nat → Word A}
    (rows : ∀ t, t ≤ m → Row C atom ρ τ k n (V t) (w t))
    (start : ∀ t, t < m → V t 0 = V (t+1) 0)
    (last : ∀ t, t < m → V t n = V (t+1) n)
    (mix : ∀ t, t < m → Cross C atom ρ τ k n (V (t+1)) (V t)) :
    Deform C atom ρ τ (k+k) (route (w 0) 0 n) (route (w m) 0 n) := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    exact (ih (fun t h => rows t (by omega)) (fun t h => start t (by omega))
      (fun t h => last t (by omega)) (fun t h => mix t (by omega))).trans
      (strip (rows _ (by omega)) (rows _ (by omega)) (start m (by omega))
        (last m (by omega)) (mix m (by omega)))

omit [Laws G] in
/-- Horizontal labels need be supplied only at the two ends of the mesh.
At interior rows existence of each short edge separately suffices. -/
private theorem choose_row {v : Nat → G}
    (all : ∀ i, i < n → ∃ x : Word A, Edge C atom τ k x ∧ v i * read ρ x = v (i+1)) :
    ∃ w, Row C atom ρ τ k n v w := by
  induction n with
  | zero => exact ⟨fun _ => [],fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨w,p⟩ := ih (fun i l => all i (by omega))
    obtain ⟨x,h⟩ := all n (by omega)
    refine ⟨fun i => if i = n then x else w i,?_⟩
    intro i hi
    by_cases e : i = n
    · subst i; simpa using h
    · simpa only [e,if_false] using p i (by omega)

theorem contract {V : Nat → Nat → G} (hm : 0 < m)
    (zero : ∀ i, i ≤ n → V 0 i = 1)
    (start : ∀ t, t < m → V t 0 = V (t+1) 0)
    (last : ∀ t, t < m → V t n = V (t+1) n)
    (flat : ∀ t, 0 < t → t < m → ∀ i, i < n →
      ∃ x : Word A, Edge C atom τ k x ∧ V t i * read ρ x = V t (i+1))
    (mix : ∀ t, t < m → Cross C atom ρ τ k n (V (t+1)) (V t))
    (top : Row C atom ρ τ k n (V m) g) :
    Deform C atom ρ τ (k+k) [] (route g 0 n) := by
  induction m generalizing g with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have bot : Row C atom ρ τ k n (V 0) (fun _ => []) := by
        intro i hi
        exact ⟨Edge.nil,by rw [LoopShortening.read,mul_one,zero i (by omega),zero (i+1) hi]⟩
      have empty (i k : Nat) : route (A:=A) (fun _ => []) i k = [] := by
        induction k generalizing i with
        | zero => rfl
        | succ k h => rw [route,h,List.nil_append]
      have h := strip bot top (start 0 hm) (last 0 hm) (mix 0 hm)
      rw [empty] at h
      exact h
    | succ m =>
      obtain ⟨w,h⟩ := choose_row (flat (m+1) (by omega) (by omega))
      exact (ih (by omega) (fun t a => start t (by omega)) (fun t a => last t (by omega))
        (fun t a b => flat t a (by omega)) (fun t a => mix t (by omega)) h).trans
        (strip h top (start _ (by omega)) (last _ (by omega)) (mix _ (by omega)))


/-- A mesh whose actual edge words, in both orientations, have a
fixed prefix budget. No restriction is imposed on their lengths. -/
structure Mesh (C : Control G) (atom : G→Prop) (ρ : A→G) (τ : Nat→A→G)
    (k m : Nat) (w : Word A) where
  V : Nat→Nat→G
  positive : 0<m
  bottom : ∀ i,i≤w.length → V 0 i=1
  top : ∀ i,i≤w.length → V m i=read ρ (w.take i)
  left : ∀ t,t≤m → V t 0=1
  right : ∀ t,t≤m → V t w.length=1
  horizontal : ∀ t,0<t → t<m → ∀ i,i<w.length →
    ∃ x : Word A, Edge C atom τ k x ∧ V t i*read ρ x=V t (i+1)
  diagonal : ∀ t,t<m → Cross C atom ρ τ k w.length (V (t+1)) (V t)
  top_edge : ∀ i,i<w.length → Edge C atom τ k (single w i)

theorem Mesh.deform {w : Word A} (P : Mesh C atom ρ τ k m w) :
    Deform C atom ρ τ (k+k) [] w := by
  have top : Row C atom ρ τ k w.length (P.V m) (single w) := by
    intro i hi
    rw [P.top _ (by omega),P.top _ hi,List.take_add_one,read_append]
    refine ⟨P.top_edge i hi,?_⟩
    rw [single,List.getElem?_eq_getElem hi]
  have h := contract P.positive P.bottom
    (fun t h=>(P.left _ (by omega)).trans (P.left _ h).symm)
    (fun t h=>(P.right _ (by omega)).trans (P.right _ h).symm)
    P.horizontal P.diagonal top
  rwa [single_route] at h

theorem Mesh.shorten
    {w : Word A} (P : Mesh C atom ρ τ k m w)
    (conv : ∀ a,C.lim (fun N=>τ N a) (ρ a))
    (comm : ∀ p v : Word A, read ρ v=1 →
        Late (fun N=>Walk atom (C.ball j) 1
          (LayerSymbol.bracket (cuts τ p N) (cuts τ v N)))) :
    Good C atom (max (1+(k+k+(k+k))) (1+j)) (cuts τ w) :=
  P.deform.closed conv comm

theorem exact_track (conv : ∀ a,C.lim (fun N=>τ N a) (ρ a))
    (comm : ∀ p v : Word A, read ρ v=1 →
        Late (fun N=>Walk atom (C.ball j) 1
          (LayerSymbol.bracket (cuts τ p N) (cuts τ v N))))
    (a : ∀ g, atom g → atom g⁻¹)
    (D : Word A) (w : List (Word A)) (P : Mesh C atom ρ τ k m (D ++ rev w.flatten))
    (fixed : Late (fun N => cuts τ D N = read ρ D))
    (short : ∀ i, (hi : i < w.length) → CutWalk C atom τ k w[i])
    (target : Nat → G)
    (round : ∀ i, i ≤ w.length → Near C r (target i) (read ρ (w.take i).flatten)) :
    Late (fun N => Track C atom target w.length (max (1+(k+k+(k+k))) (1+j)) (r+1+k)
      (fun i => (prefixAt τ D w i N)⁻¹) (read ρ D)⁻¹) := by
  have e := (P.top _ (Nat.le_refl _)).symm.trans (P.right m (Nat.le_refl _))
  rw [List.take_length,read_append,read_rev] at e
  have endEq : read ρ D = read ρ w.flatten := by
    have q := congrArg (fun x => x * read ρ w.flatten) e
    simpa only [assoc,left_inv,mul_one,one_mul] using q
  have init := (P.shorten conv comm).2 _ (C.const 1)
  have vs : Late (fun N => ∀ i, i < w.length+1 → Near C (r+1) (target i)
      (prefixAt τ D w i N)) := by
    apply Late.finite
    intro i hi
    have h := C.times (approx C conv (D ++ rev w.flatten)) (approx C conv (w.take i).flatten)
    rw [read_append,read_rev,endEq,right_inv,one_mul] at h
    exact late_near h (round i (by omega))
  have es : Late (fun N => ∀ i, i < w.length → Walk atom
      (C.ball k) 1 (cuts τ (w[i]?.getD []) N)) := by
    apply Late.finite
    intro i hi
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    exact short i hi
  apply ((init.both fixed).both (vs.both es)).imp
  rintro N ⟨⟨t,z⟩,v,b⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [one_mul] at t
    have init' := t.invert a (Q:=C.ball (max (1+(k+k+(k+k))) (1+j))) (fun _ q => C.inv q)
    rw [←inv_unique (one_mul (1:G))] at init'
    rw [prefixAt,show cuts τ (w.take 0).flatten N = 1 from rfl,mul_one]
    exact init'
  · rw [prefix_end,z]
  · intro i hi
    exact C.mono (Nat.le_add_right _ _) (Near.invert (v i (by omega)))
  · intro i hi
    have q := b i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at q
    rw [prefix_next τ D w hi]
    exact (q.shift (v i (by omega))).invert a (fun _ u => u.invert)


#print axioms Mesh.shorten
#print axioms exact_track
end SFTDimension.PrefixBufferedMesh
