import CompressionTime
import SFTDimension.LatticePath

/-! # The stable-subgroup graph and the finite local path criterion

The same construction works for ordinary finite generating sets and
for their saturations. The latter need not be finitely generated over ℤ.
-/

namespace SFTDimension.Compression
open LatticePath

variable {X : Type*} [AddCommGroup X]

abbrev Node (T : AddAut X) := {D : AddSubgroup X // Stable T D}

variable {T : AddAut X}

def joinNode (D E : Node T) : Node T :=
  ⟨D.val ⊔ E.val, by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr ⟨_,D.property y hy,_,E.property z hz,(map_add T y z).symm⟩⟩

def advance (D : Node T) : Node T :=
  ⟨D.val.map (AddEquiv.toAddMonoidHom T), by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,D.property x hx,rfl⟩⟩

def system (T : AddAut X) : System (Node T) where
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  join := joinNode
  left _ _ := le_sup_left (α := AddSubgroup X)
  right _ _ := le_sup_right (α := AddSubgroup X)
  lub := fun h k => sup_le (α := AddSubgroup X) h k
  T := advance
  stable := by
    rintro D _ ⟨x,hx,rfl⟩
    exact D.property x hx
  T_join D E := Subtype.ext (AddSubgroup.map_sup D.val E.val _)

theorem power_image (D : Node T) (k : ℕ) {y : X} :
    y ∈ ((system T).power k D).val ↔ ∃ x ∈ D.val, (T ^ k) x = y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero]
    exact ⟨fun hy => ⟨y,hy,rfl⟩,fun ⟨x,hx,e⟩ => (show x = y from e) ▸ hx⟩
  | succ k ih =>
    rw [pow_succ']
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (ih (y := z)).mp hz
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,(ih (y := (T ^ k) x)).mpr ⟨x,hx,rfl⟩,rfl⟩

theorem power_le_iff {D E : Node T} {k : ℕ} :
    (system T).power k D ≤ E ↔ ∀ x ∈ D.val, (T ^ k) x ∈ E.val := by
  constructor
  · intro h x hx
    exact h ((power_image _ _).mpr ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := (power_image D k).mp hy
    exact h x hx

/-- Ascend from the lower vertex through sums with time images. -/
def climb {L : Type*} [LE L] {S : System L} {D E : L} {n : ℕ}
    (h : S.Band E n D) : Path S D E := by
  induction n generalizing D with
  | zero =>
    have e : D = E := S.antisymm h.2 h.1
    exact e ▸ Path.nil D
  | succ n ih =>
    exact (Path.edge _ _ (S.diagonal h (S.selfEdge D))).comp (ih (S.raise_band h))

theorem common_path {L : Type*} [LE L] {S : System L} {D E : L} {m n : ℕ}
    (a : S.power m D ≤ E) (b : S.power n E ≤ D) : Nonempty (Path S D E) := by
  have hD : S.Band (S.join D E) n D :=
    ⟨by rw [S.power_join]; exact S.lub (S.power_le n D) b,S.left _ _⟩
  have hE : S.Band (S.join D E) m E :=
    ⟨by rw [S.power_join]; exact S.lub a (S.power_le m E),S.right _ _⟩
  exact ⟨(climb hD).comp (climb hE).rev⟩

theorem power_inclusion {D E : Node T} {m : ℕ} (a : (system T).power m D ≤ E) :
    unionTime D.property ≤ unionTime E.property := by
  rintro x ⟨n,hx⟩
  exact ⟨m+n,by rw [pow_add]; exact power_le_iff.mp a _ hx⟩

theorem path_equal {D E : Node T} (p : Path (system T) D E) :
    unionTime D.property = unionTime E.property := by
  induction p with
  | nil => rfl
  | edge D E e => exact le_antisymm (power_inclusion (m := 0) e.1) (power_inclusion (m := 1) e.2)
  | rev _ ih => exact ih.symm
  | comp _ _ ip iq => exact ip.trans iq

def extend (s : Submonoid ℕ) (D : Node T) : Node T :=
  ⟨sat s D.val,D.property.saturate s⟩

def Generated (D : Node T) : Prop :=
  ∃ F : Finset X, AddSubgroup.closure (F : Set X) = D.val

theorem finite_time {E : Node T} {F : Finset X} (h : ∀ x ∈ F, x ∈ unionTime E.property) :
    ∃ k : ℕ, ∀ x ∈ F, (T ^ k) x ∈ E.val := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨m,hx⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨n,hn⟩ := ih (fun y hy => h _ (Finset.mem_insert_of_mem hy))
    refine ⟨m+n,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact E.property.later (Nat.le_add_right _ _) hx
    · exact E.property.later (Nat.le_add_left _ _) (hn _ hy)

/-- Equality of local inverse-time unions forces a *uniform* power
inclusion, by clearing time simultaneously on the finite generators. -/
theorem finite_power {s : Submonoid ℕ} {D E : Node T} (hd : Generated D)
    (h : unionTime (extend s D).property ≤ unionTime (extend s E).property) :
    ∃ k : ℕ, (system T).power k (extend s D) ≤ extend s E := by
  obtain ⟨F,hF⟩ := hd
  have gen : ∀ x ∈ F, x ∈ D.val := by
    rw [← hF]
    exact fun _ hx => AddSubgroup.subset_closure hx
  have tmp : ∀ x ∈ F, x ∈ unionTime (extend s E).property :=
    fun x hx => h (le_unionTime _ (le_sat s _ (gen x hx)))
  obtain ⟨k,hk⟩ := finite_time tmp
  have total : D.val ≤ (extend s E).val.comap (AddEquiv.toAddMonoidHom (T^k : AddAut X)) := by
    rw [← hF, AddSubgroup.closure_le]
    exact fun x hx => hk x hx
  refine ⟨k,power_le_iff.mpr ?_⟩
  rintro x ⟨d,hd,hx⟩
  have tx : (T ^ k) (d • x) ∈ (extend s E).val := total hx
  obtain ⟨e,he,hxe⟩ := tx
  exact ⟨e*d,s.mul_mem he hd,by rw [mul_smul, ← map_nsmul]; exact hxe⟩

/-- A local membership check can equivalently be witnessed by a finite
zigzag of lattice inclusions with a return factor given by time. -/
theorem path_iff (s : Submonoid ℕ) {D E : Node T} (hd : Generated D) (he : Generated E) :
    Nonempty (Path (system T) (extend s D) (extend s E)) ↔
      sat s (unionTime D.property) = sat s (unionTime E.property) := by
  rw [sat_unionTime, sat_unionTime]
  change _ ↔ unionTime (extend s D).property = unionTime (extend s E).property
  constructor
  · exact fun ⟨p⟩ => path_equal p
  · intro h
    obtain ⟨_,a⟩ := finite_power hd h.le
    obtain ⟨_,b⟩ := finite_power he h.ge
    exact common_path a b

end SFTDimension.Compression
