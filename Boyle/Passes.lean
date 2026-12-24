import Boyle.Shear
import Boyle.Cover
import Boyle.Descent

/-!
# Making both presentations positive

Levels range from 0 to m. The first pass, in decreasing level order,
fills every column of N strictly beyond the successor level of each
row. The last shear of this pass also fills the remaining columns of M.
The second pass copies the full top column of N into each lower column.
All moves use one similarity at both endpoints, preserving the mixed
annihilation identity.
-/

namespace RationalDescent
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h : ι → ℕ} {m : ℕ}

private theorem secondPass (top : ∃ i, h i = m)
    (k : ℕ) (hk : k ≤ m) (M N : Matrix ι ι ℚ) (pm : Pos M) (nn : NN N)
    (full : ∀ a b, k ≤ h b → 0 < N a b)
    (upper : ∀ a b, 0 < N a b → h a < h b ∨ k ≤ h b)
    (kill : Kill M N m (N-M)) : Chain ι M ι N := by
  induction k generalizing M N with
  | zero => exact descend cover m M N pm (fun i j => full i j (Nat.zero_le _)) kill
  | succ k ih =>
    obtain ⟨x,xt⟩ := top
    have sn : Safe (fun i => h i = m) (fun i => h i = k) N := by
      intro i l j _ hl hn
      have := upper l j hn
      exact full i j (by omega)
    obtain ⟨L,R,cl,cr,_,nr,gl,gr,kr⟩ :=
      shear (fun i => h i = m) (fun i => h i = k) (fun i hi hj => by omega)
        pm.nn nn (fun i _ j _ _ _ => pm i j) sn kill
    refine cl.trans ((ih (by omega) L R (fun i j => (gl i j).mpr (.inl (pm i j)))
      nr ?_ ?_ kr).trans cr.symm)
    · intro a b hb
      apply (gr a b).mpr
      rcases hb.eq_or_lt with he|hl
      · exact .inr ⟨he.symm, x, xt, full a x (by omega)⟩
      · exact .inl (full a b hl)
    · intro a b hab
      rcases (gr a b).mp hab with old|⟨hb,_⟩
      · have := upper a b old
        omega
      · exact .inr hb.ge

private theorem firstPass (k : ℕ) (hk : k ≤ m) (M N : Matrix ι ι ℚ)
    (le : ∀ i, h i ≤ m) (top : ∃ i, h i = m) (bot : ∃ i, h i = 0)
    (nm : NN M) (nn : NN N)
    (col : ∀ a b, 0 < M a b ↔ h b = 0 ∨ k = 0)
    (upper : ∀ a b, 0 < N a b → h a < h b ∨ h a = m ∧ h b = m)
    (succ : ∀ a, h a < m → ∃ b, h b = h a + 1 ∧ 0 < N a b)
    (last : ∀ a b, m ≤ h a + 1 → h b = m → 0 < N a b)
    (fill : ∀ a b, k ≤ h a + 1 → h a + 1 < h b → 0 < N a b)
    (kill : Kill M N m (N-M)) : Chain ι M ι N := by
  induction k generalizing M N with
  | zero =>
    refine secondPass top m le_rfl M N
      (fun a b => (col a b).mpr (.inr rfl)) nn ?_ ?_ kill
    · intro a b hb
      have := le b
      by_cases endrow : m ≤ h a + 1
      · exact last a b endrow (by omega)
      · exact fill a b (by omega) (by omega)
    · intro a b hn
      have := upper a b hn
      omega
  | succ k ih =>
    have sm : Safe (fun i => h i = k) (fun i => k < h i) M := by
      intro i x j _ _ hm
      exact (col i j).mpr ((col x j).mp hm)
    have sn : Safe (fun i => h i = k) (fun i => k < h i) N := by
      intro i x j hi hx hn
      have hu := upper x j hn
      by_cases endrow : m ≤ h i + 1
      · have := le j
        exact last i j endrow (by omega)
      · exact fill i j (by omega) (by omega)
    obtain ⟨L,R,cl,cr,nl,nr,gl,gr,kr⟩ :=
      shear (fun i => h i = k) (fun i => k < h i)
        (fun i hi hj => by omega) nm nn sm sn kill
    have keep (a b) (ab : 0 < N a b) := (gr a b).mpr (.inl ab)
    refine cl.trans ((ih (by omega) L R nl nr ?_ ?_ ?_ ?_ ?_ kr).trans cr.symm)
    · intro a b
      rw [gl]
      constructor
      · rintro (old|⟨_,x,hx,hax⟩)
        · have := (col a b).mp old
          omega
        · have := (col a x).mp hax
          omega
      · rintro (hb|hk0)
        · exact .inl ((col a b).mpr (.inl hb))
        · by_cases hb : h b = 0
          · exact .inl ((col a b).mpr (.inl hb))
          obtain ⟨x,hx⟩ := bot
          exact .inr ⟨by omega,x,by omega,(col a x).mpr (.inl hx)⟩
    · intro a b hab
      rcases (gr a b).mp hab with old|⟨hb,x,hx,hax⟩
      · exact upper a b old
      · have := upper a x hax
        omega
    · intro a ha
      obtain ⟨b,hb,ab⟩ := succ a ha
      exact ⟨b,hb,keep a b ab⟩
    · exact fun a b ha hb => keep a b (last a b ha hb)
    · intro a b ha hb
      rcases ha.eq_or_lt with he|hl
      · obtain ⟨x,hx,hax⟩ := succ a (by omega)
        exact (gr a b).mpr (.inr ⟨by omega,x,by omega,hax⟩)
      · exact keep a b (fill a b hl hb)

/-- Remove the initial zeros by two passes and descend in the positive cone. -/
theorem joinPresentations {M N : Matrix ι ι ℚ}
    (p : Initial h m M N) (kill : Kill M N m (N-M)) : Chain ι M ι N := by
  by_cases hm : m = 0
  · subst m
    rw [Kill] at kill
    rw [sub_eq_zero.mp kill]
    exact .refl _
  refine firstPass m le_rfl M N p.le p.top p.bot p.left p.right
    ?_ p.upper p.succ p.last ?_ kill
  · intro a b
    simp [p.col,hm]
  · intro a b ha hb
    have := p.le b
    omega

end RationalDescent

