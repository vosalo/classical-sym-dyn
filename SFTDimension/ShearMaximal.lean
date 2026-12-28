import SFTDimension.ShearAutomatic

/-! Restriction across a primitive initial component that reaches all
remaining vertices. The downstream part need not be irreducible. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeTransport BridgeEnds BridgeGrowth MultiBridgeImage Components

variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
    {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)}

def Rooted (_P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  ∀ j, ∃ n i, 0 < mult (X.thenM (H.pow n)) i j

private theorem closed_power {A : Mat d d} {b : Fin d → Bool} (a : Closed b A)
    (n : Nat) : Closed b (A.pow n) := by
  induction n with
  | zero => exact carries_id _
  | succ n ih => exact Carries.thenM ih a

theorem maximal (p : Primitive P) (x : Rooted P X H)
    {b : Fin (d+e) → Bool} (hb : Closed b (upper P X H)) (out : ∃ j, b j ≠ true) :
    ∀ i, b i = true → down d e i = true := by
  intro i hi
  cases i using Fin.addCases with
  | right i => exact down_right i
  | left i =>
    have full (j : Fin d) : b (j.castAdd e) = true := by
      obtain ⟨n,_,pos⟩ := powers_positive p
      apply closed_power hb n _ _ hi
      rw [power_upper,upper_ll]
      exact pos n (Nat.le_refl _) i j
    obtain ⟨j,hj⟩ := out
    apply False.elim
    apply hj
    cases j using Fin.addCases with
    | left j => exact full j
    | right j =>
      obtain ⟨n,u,a⟩ := x j
      obtain ⟨v,m1,m2⟩ := split_pos a
      have inside : b (v.natAdd d) = true := hb _ _ (full u) (by rwa [upper_lr])
      exact closed_power hb n _ _ inside (by rwa [power_upper,upper_rr])

theorem proper_image (p : Primitive P) (q : Primitive Q) (y : Rooted Q Y G)
    {b : Fin (r+f) → Bool} (hb : Closed b (upper Q Y G)) (v : Carries b (down d e) S)
    (a : SE (upper P X H) (upper Q Y G) R S m) :
    ∀ i, b i = true → down r f i = true := by
  apply maximal q y hb
  let j : Fin d := ⟨0,p.1⟩
  obtain ⟨i,hi⟩ := BridgeProducts.column p (Product.power P m) j
  have t : 0 < mult (R.thenM S) (i.castAdd e) (j.castAdd e) := by
    rw [show R.thenM S = (upper P X H).pow m from Mat.ext (funext a.rs),
      power_upper,upper_ll]
    exact hi
  obtain ⟨k,_,b⟩ := split_pos t
  refine ⟨k,fun h => ?_⟩
  have u := v _ _ h b
  rw [down_left] at u
  contradiction

theorem rooted_carries (p : Primitive P) (q : Primitive Q) (y : Rooted Q Y G)
    (a : SE (upper P X H) (upper Q Y G) R S m) :
    Carries (down d e) (down r f) R := by
  have u := down_closed P X H
  have k := proper_image p q y (closed_push u a.forward) (carries_se u a) a
  exact fun i j h e => k j (carries_push (down d _) R i j h e)

theorem rooted_transport (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G) (hg : ∀ j, Components.Reach G j j)
    {b : Fin (r+f) → Bool} (hb : Closed b (upper Q Y G))
    (w : Carries (down d e) b R) (v : Carries b (down d e) S)
    (a : SE (upper P X H) (upper Q Y G) R S m) :
    b = down r f := by
  have sub := proper_image p q y hb v a
  have back := rooted_carries q p x a.flip
  funext j
  cases j using Fin.addCases with
  | left i =>
    have t := sub (i.castAdd f)
    rw [down_left] at t ⊢
    cases u : b (i.castAdd f)
    · rfl
    · exact (Bool.false_ne_true (t u)).elim
  | right j =>
    rw [down_right]
    obtain ⟨i,hi⟩ := recurrent_column hg m j
    have t : 0 < mult (S.thenM R) (i.natAdd r) (j.natAdd r) := by
      rw [show S.thenM R = (upper Q Y G).pow m from Mat.ext (funext a.sr),
        power_upper,upper_rr]
      exact hi
    obtain ⟨u,h,k⟩ := split_pos t
    exact w u _ (back _ _ (down_right i) h) k

theorem rooted_auto (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G)
    (hg : ∀ j, Components.Reach G j j) (hh : ∀ i, Components.Reach H i i)
    (a : SE (upper P X H) (upper Q Y G) R S m) :
    ∃ D T E F U J, R = upper D T E ∧ S = upper F U J := by
  have w := carries_push (down d e) R
  have v := carries_push (down r f) S
  have u := down_closed P X H
  have t := down_closed Q Y G
  rw [rooted_transport p q x y hg (closed_push u a.forward) w (carries_se u a) a] at w
  rw [rooted_transport q p y x hh (closed_push t a.backward) v (carries_se t a.flip) a.flip] at v
  obtain ⟨D,T,E,b⟩ := FlagTriangle.decompose w
  obtain ⟨F,U,J,c⟩ := FlagTriangle.decompose v
  exact ⟨D,T,E,F,U,J,b,c⟩

theorem rooted_restrict (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G)
    (hg : ∀ j, Components.Reach G j j) (hh : ∀ i, Components.Reach H i i)
    (a : Product (upper P X H) (upper Q Y G) R) :
    ∃ D T E, R = upper D T E ∧ Product P Q D ∧ Product H G E := by
  obtain ⟨b,hb,cw,masks,V,k,se,cv⟩ := transport a (down d e) (down_closed P X H)
  have he := rooted_transport p q x y hg hb cw cv se
  subst b
  obtain ⟨D,T,E,_,_,_,rfl,_⟩ := rooted_auto p q x y hg hh se
  obtain ⟨pd,pe⟩ := BridgeUnpad.unpad masks
  exact ⟨D,T,E,rfl,pd,pe⟩

#print axioms rooted_carries
#print axioms rooted_transport
#print axioms rooted_auto
#print axioms rooted_restrict
end SFTDimension.Shear
