import SFTDimension.ShearDescent

/-! Exact gluing at a source cut. The target downstream matrix need not
be irreducible. The transfer obligation is kept explicit for induction. -/
namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite MultiBridgeImage
variable {d e r f k l : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {L : ZMat (d+e) (r+f)}

theorem Attains.late {R : ZMat d r} (a : Attains P Q R) :
    ∃ k, ∀ n ≥ k, ∃ D, Product P Q D ∧ R.mul (integral (Q.pow n)) = integral D := by
  obtain ⟨k,D,p,h⟩ := a.2
  refine ⟨k,fun n le => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨_,p.append (Product.power Q m),?_⟩
  apply ZMat.ext; funext x
  change Q.pow (k+m) (R x) = Q.pow m (D x)
  rw [Mat.pow_add,h]

theorem Attains.early {R : ZMat d r} (c : ∀ x, R (P x) = Q (R x)) (n : Nat)
    (a : Attains P Q (R.mul (integral (Q.pow n)))) : Attains P Q R :=
  Attains.cancel_right (Product.power Q n) c a

def advanced (L : ZMat (d+e) (r+f)) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) (n : Nat) :=
  L.mul (integral ((upper Q Y G).pow n))

theorem parts (tr : Tri L) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) (n : Nat) :
    Tri (advanced L Q Y G n) ∧
    src (advanced L Q Y G n) = (src L).mul (integral (Q.pow n)) ∧
    dst (advanced L Q Y G n) = (dst L).mul (integral (G.pow n)) := by
  unfold advanced
  rw [power_upper,src_mul (tri_upper _ _ _),dst_mul tr,src_upper,dst_upper]
  exact ⟨tr.mul (tri_upper _ _ _),rfl,rfl⟩

theorem cut (tr : Tri L) (fw : ∀ x, L (upper P X H x) = upper Q Y G (L x))
    (p : Attains P Q (src L)) (q : Attains H G (dst L))
    (run : ∀ n (D : Mat d r) (E : Mat e f), Product P Q D → Product H G E →
      src (advanced L Q Y G n) = integral D → dst (advanced L Q Y G n) = integral E →
      Balanced P G (X.thenM E) (D.thenM Y) (off (advanced L Q Y G n)) →
      Attains (upper P (X.thenM E) G) (upper P (D.thenM Y) G) (U (off (advanced L Q Y G n)))) :
    Attains (upper P X H) (upper Q Y G) L := by
  obtain ⟨a,u⟩ := p.late
  obtain ⟨b,v⟩ := q.late
  let n := a+b
  obtain ⟨D,s,t⟩ := u n (Nat.le_add_right _ _)
  obtain ⟨E,i,j⟩ := v n (Nat.le_add_left _ _)
  obtain ⟨tri,c,z⟩ := parts tr Q Y G n
  apply Attains.early fw n
  apply glue tri _ (c.trans t) (z.trans j) s i (run n D E s i (c.trans t) (z.trans j))
  intro x
  change (upper Q Y G).pow n (L (upper P X H x)) = upper Q Y G ((upper Q Y G).pow n (L x))
  rw [fw,Mat.pow_turn]

theorem restricted (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (y : PositiveEntry Y)
    (tr : Tri L) (a : Attains (upper P X H) (upper Q Y G) L) :
    Attains P Q (src L) ∧ Attains H G (dst L) := by
  obtain ⟨fw,n,R,w,e⟩ := a
  obtain ⟨D,T,E,rfl,s,t⟩ := restrict_product p h q g y w
  have eq : advanced L Q Y G n = integral (upper D T E) := ZMat.ext (funext e)
  have fwd : (integral (upper P X H)).mul L = L.mul (integral (upper Q Y G)) :=
    ZMat.ext (funext fw)
  have c := congrArg src fwd
  have b := congrArg dst fwd
  rw [src_mul tr,src_mul (tri_upper _ _ _),src_upper,src_upper] at c
  rw [dst_mul (tri_upper _ _ _),dst_mul tr,dst_upper,dst_upper] at b
  obtain ⟨_,l,r⟩ := parts tr Q Y G n
  rw [eq,src_upper] at l
  rw [eq,dst_upper] at r
  exact ⟨Attains.early (fun x => congrArg (fun M => M x) c) n ((Attains.of_product s).cast l),
    Attains.early (fun x => congrArg (fun M => M x) b) n ((Attains.of_product t).cast r)⟩

theorem attain_path {R : Mat d r} {V : Dim P → Dim Q} (rep : Represents V R k)
    (c : ∀ x, R (P x) = Q (R x)) : Attains P Q (integral R) ↔ Path P Q V := by
  rw [path_iff_product rep]
  constructor
  · rintro ⟨_,n,D,h,e⟩
    have eq : R.thenM (Q.pow n) = D := Mat.ext (funext e)
    exact ⟨n,eq.symm ▸ h⟩
  · rintro ⟨n,h⟩
    exact ⟨c,n,_,h,fun _ => rfl⟩

#print axioms cut
#print axioms restricted
end SFTDimension.Shear
