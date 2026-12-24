import SFTDimension.LayerCyclic

/-!
The actual normalized cut, with the multiplications in the order of
precomposing by the inverse of the cut. The left multiplier is unchanged
in the word quotient. The right multiplier acquires the suffix rc.
-/
namespace SFTDimension.LayerSymbol.Poly
open Laws
variable {J : Type} [DecidableEq J] {n : Nat}

def up (t : Triple J) := E t.a t.b
def lo (t : Triple J) := E t.b t.a
def sw (t : Triple J) := up t 0 * (lo t 0)⁻¹ * up t 0
def wl (t : Triple J) (p q : Nat) := sw t * lo t p * (up t q)⁻¹
def wr (t : Triple J) (p q : Nat) := lo t q * sw t * lo t p
def rc (t : Triple J) (p q : Nat) := (wr t p q * (wl t p q)⁻¹)⁻¹

theorem updated_words (t : Triple J) (u v : W J) (p q : Nat) :
    (roots t n).updated p q (pr n false u) (pr n false v) =
      (pr n false u, pr n false (v * rc t p q)) := by
  rw [Roots.updated,right_inv,←inv_unique (mul_one (1:Q J n false)),mul_one]
  rfl

theorem cut_rel (t : Triple J) (hn : 0 < n) {u v : W J}
    (h : Rel (n-1) false u v)
    (last : ∀ i j, v⁻¹.act (u.act (unit j)) i n = unit j i n) :
    ∃ r : Nat, r < n+1 ∧ Rel n false u (v * rc t (n+1-r) r) := by
  obtain ⟨r,lt,eq⟩ := cut t hn h last
  rw [updated_words] at eq
  refine ⟨r,lt,pe.mp ?_⟩
  apply cancelL (c:=(pr n false (v * rc t (n+1-r) r))⁻¹)
  rw [left_inv]
  exact eq

theorem cut_rel_eq (t : Triple J) (hn : 0 < n) {u v : W J}
    (h : Rel (n-1) false u v)
    (last : ∀ z i, u.act z i n = v.act z i n) :
    ∃ r : Nat, r < n+1 ∧ Rel n false u (v * rc t (n+1-r) r) := by
  apply cut_rel t hn h
  intro i j
  have eq : Same n (u.act (unit j)) (v.act (unit j)) := by
    intro a d hd
    by_cases e : d=n
    · subst d; exact last _ _
    exact agree h _ _ _ (by omega)
  have f := same_act v⁻¹ eq i n (Nat.le_refl _)
  rw [rev_act] at f
  exact f

theorem rc_below (t : Triple J) {p q : Nat} (hp : 0 < p) (h : n+1 < p+q) :
    Rel n false (rc t p q) 1 := by
  have a := (roots t n).move_below (r:=q) h (by omega) (pr n false 1) (pr n false 1)
  rw [Nat.add_sub_cancel,updated_words,pmul,pone,one_mul] at a
  exact pe.mp (congrArg Prod.snd a)

end SFTDimension.LayerSymbol.Poly
