import SFTDimension.PhaseRecut

/-! Extend the exact principal action to the original periodic
coordinates, independent of enumerations and phases of the original
system. The complementary (hub-hitting) action is identity. -/
namespace SFTDimension.PhaseSupply.Inventory
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open Periodic PeriodicAction
noncomputable section
variable {d e : Nat} {M : Mat e e} {A : Counts d} {o : Fin d}
  {p : Fin e} {D : Fin d→Nat} {h : Nat}
variable (f : RankTiling.Iso (Rectangle.unit M (Nat.le_refl e)) (lab A))
    (g : Normal A o D h)

def principal (k : Nat) (x : Points (Basis.count D k) k) : Words A :=
  orbit (name g k x.1) x.2.val

theorem principal_inj (k : Nat) : Function.Injective (principal g k) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have w : orbit (name g k i) s.val (-((s.val:Nat):Int)) (name g k i) := by
    simp [orbit,show -((s.val:Nat):Int)+(s.val:Nat)=0 by omega]
  change orbit (name g k i) s.val=orbit (name g k j) t.val at eq
  rw [eq] at w
  have e : Basis.label D k i=Basis.label D k j :=
    congrArg (fun z : Letter A => z.edge.src) w.1
  have v := congrArg (fun z=> (Basis.vertices D k).idxOf z) e
  have z1 := congrArg Fin.val (Basis.rank_label i (Basis.duration i) (Basis.positive i))
  have z2 := congrArg Fin.val (Basis.rank_label j (Basis.duration j) (Basis.positive j))
  have ij : i=j := Fin.ext (z1.symm.trans (v.trans z2))
  subst j
  rw [orbit_phase,name_len] at eq
  have se : s=t := Fin.ext (by
    rw [Int.emod_eq_of_lt (by omega) (by have := s.isLt; omega),
      Int.emod_eq_of_lt (by omega) (by have := t.isLt; omega)] at eq
    omega)
  subst t; rfl

theorem principal_step (k : Nat) (x : Points (Basis.count D k) k) :
    principal g k (step x)=shift (principal g k x) 1 := by
  rw [principal,principal,Supply.orbit_shift_add]
  change orbit (name g k x.1) (advance x.2 1).val=orbit (name g k x.1) (x.2.val+1)
  rw [orbit_phase,name_len]
  change (((x.2.val+1)%k:Nat):Int)%k=(x.2.val+1)%k
  rw [Int.natCast_emod,Int.natCast_add,Int.natCast_one,Int.emod_emod]

def source (k : Nat) (x : Points (Basis.count D k) k) : Point M :=
  (code_surj f (orbit_tiled (x:=name g k x.1) rfl x.2.val)).choose

theorem source_spec (k : Nat) (x : Points (Basis.count D k) k) :
    code f (source f g k x)=principal g k x :=
  (code_surj f (orbit_tiled (x:=name g k x.1) rfl x.2.val)).choose_spec

theorem source_period (k : Nat) (x : Points (Basis.count D k) k) :
    Least (source f g k x) k := period f (source_spec f g k x) (name_len g x.1)

def embedding (k : Nat) (x : Points (Basis.count D k) k) : Index M k :=
  locate (source_period f g k x)

theorem embedding_spec (k : Nat) (x : Points (Basis.count D k) k) :
    code f (OrbitCount.decode M k (embedding f g k x)).val=principal g k x := by
  unfold embedding
  rw [located,source_spec]

theorem embedding_inj (k : Nat) : Function.Injective (embedding f g k) := by
  intro x y he
  apply principal_inj g k
  rw [←embedding_spec f g k x,←embedding_spec f g k y,he]

theorem embedding_step (k : Nat) (x : Points (Basis.count D k) k) :
    embedding f g k (step x)=step (embedding f g k x) := by
  apply OrbitCount.decode_injective M k
  apply Subtype.ext
  apply code_inj f
  rw [embedding_spec,OrbitCount.decode_step,code_shift,embedding_spec,principal_step]

/-- At every classified period, the image of the principal coordinate
embedding is exactly the hub-avoiding periodic subset. -/
theorem embedding_image (k : Nat) (kh : k≤h) (x : Index M k) :
    (∃ y,embedding f g k y=x) ↔ Avoids o (code f (OrbitCount.decode M k x).val) := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [embedding_spec]
    exact g.avoids _ _ _
  · intro no
    obtain ⟨i,t,e⟩ := covers_point f g kh (OrbitCount.decode M k x).property no
    have kp : 0<k := Basis.positive i
    have tlo := Int.emod_nonneg t (by omega : (k:Int)≠0)
    have thi := Int.emod_lt_of_pos t (by omega : 0<(k:Int))
    let y : Points (Basis.count D k) k := (i,⟨(t%k).toNat,by omega⟩)
    refine ⟨y,?_⟩
    apply OrbitCount.decode_injective M k
    apply Subtype.ext
    apply code_inj f
    rw [embedding_spec,e,principal,orbit_phase,name_len]
    change ((t%k).toNat:Int)%k=t%k
    rw [Int.toNat_of_nonneg tlo,Int.emod_emod]

end
end SFTDimension.PhaseSupply.Inventory

namespace SFTDimension.Periodic
noncomputable section
variable {a b k : Nat} {α β : Type}

def onImage (f : α→β) (p : α→α) (y : β) : β := by
  classical
  exact if h : ∃ x,f x=y then f (p h.choose) else y

theorem onImage_on (f : α→β) (fi : Function.Injective f) (p : α→α) (x : α) :
    onImage f p (f x)=f (p x) := by
  unfold onImage
  rw [dif_pos ⟨x,rfl⟩]
  apply congrArg (f ∘ p)
  exact fi (Classical.choose_spec (show ∃ z,f z=f x from ⟨x,rfl⟩))

theorem onImage_out (f : α→β) (p : α→α) (y : β) (no : ∀ x,f x≠y) :
    onImage f p y=y := by
  unfold onImage
  rw [dif_neg (fun ⟨x,e⟩=>no x e)]

def extendOnImage (f : α→β) (fi : Function.Injective f) (p : Perm α) : Perm β where
  act := onImage f p.act
  undo := onImage f p.undo
  left y := by
    by_cases h : ∃ x,f x=y
    · obtain ⟨x,rfl⟩:=h
      rw [onImage_on f fi,onImage_on f fi,p.left]
    · have no : ∀ x,f x≠y := fun x e=>h ⟨x,e⟩
      rw [onImage_out _ _ _ no,onImage_out _ _ _ no]
  right y := by
    by_cases h : ∃ x,f x=y
    · obtain ⟨x,rfl⟩:=h
      rw [onImage_on f fi,onImage_on f fi,p.right]
    · have no : ∀ x,f x≠y := fun x e=>h ⟨x,e⟩
      rw [onImage_out _ _ _ no,onImage_out _ _ _ no]

theorem step_inj : Function.Injective (@step a k) := by
  intro x y eq
  have e : (step x).1=(step y).1 := congrArg Prod.fst eq
  apply Prod.ext (show x.1=y.1 from e)
  have he := congrArg Prod.snd eq
  change advance x.2 1=advance y.2 1 at he
  have c := congrArg (fun v=>advance v (k-1%k)) he
  simpa only [advance_back] using c

theorem step_outside (f : Points b k→Points a k)
    (comm : ∀ x,f (step x)=step (f x)) (y : Points a k)
    (no : ∀ x,f x≠y) :
    ∀ x,f x≠step y := by
  intro x hx
  let z : Points b k := (x.1,advance x.2 (k-1%k))
  have eq : step z=x := Prod.ext rfl (back_advance x.2 1)
  apply no z
  apply step_inj
  rw [←comm,eq,hx]

theorem extendOnImage_commutes (f : Points b k→Points a k)
    (fi : Function.Injective f) (comm : ∀ x,f (step x)=step (f x))
    (p : Perm (Points b k)) (hp : Commutes p) :
    Commutes (extendOnImage f fi p) := by
  intro y
  by_cases h : ∃ x,f x=y
  · obtain ⟨x,rfl⟩:=h
    change onImage f p.act (step (f x))=step (onImage f p.act (f x))
    rw [←comm,onImage_on f fi,onImage_on f fi,hp,comm]
  · have no : ∀ x,f x≠y := fun x e=>h ⟨x,e⟩
    change onImage f p.act (step y)=step (onImage f p.act y)
    rw [onImage_out _ _ _ (step_outside f comm y no),onImage_out _ _ _ no]

end
end SFTDimension.Periodic

namespace SFTDimension.Rectangle.Retiming.Signed
open Periodic
variable {a b : Nat}
theorem part_sign {k : Nat} (p : Perm (Points a k)) (hk : 0<k) (s : a=b∨2≤b) :
    sign (part b p)=sign p := by
  unfold part
  split
  next e => subst b; rfl
  next ne => exact realize_sign hk _ _ (fun h=>by omega)

theorem part_gyr {k : Nat} (p : Perm (Points a k)) (hk : 0<k) (s : a=b∨2≤b) :
    gyration (part b p)=gyration p := by
  unfold part
  split
  next e=>subst b; rfl
  next ne=> rw [realize_gyration (by omega) hk,gyration,Nat.mod_mod]

/-- The reduced action already carries the entire sign-gyration cost.
This assertion includes empty principal systems at absent periods. -/
theorem reduced_sg {r l : Nat→Nat} {m k : Nat} (S : Supply r l m)
    (p : System r) (hk : 0<k) (hm : k≤m) :
    sg (reduced l p) k=sg p k := by
  unfold sg
  have h : carry (fun n=>sign (reduced l p n)) k=carry (fun n=>sign (p n)) k := by
    apply Relative.carry_below
    intro n hp hn
    exact part_sign (p n) hp (S.pair n hp (by omega))
  rw [h]
  exact congrArg (fun z=>(z+offset k (carry (fun n=>sign (p n)) k))%k)
    (part_gyr (p k) hk (S.pair k hk hm))

#print axioms reduced_sg
end SFTDimension.Rectangle.Retiming.Signed

namespace SFTDimension.PhaseSupply.Inventory
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound Periodic PeriodicAction
noncomputable section
variable {d e : Nat} {M : Mat e e} {A : Counts d} {o : Fin d}
  {D : Fin d→Nat} {h : Nat}
variable (f : RankTiling.Iso (Rectangle.unit M (Nat.le_refl e)) (lab A))
    (g : Normal A o D h)
variable (p : System (Basis.count D)) (hp : ∀j,Commutes (p j))

def principalSystem : System (OrbitCount.count M) :=
  fun k=>extendOnImage (embedding f g k) (embedding_inj f g k) (p k)

include hp in
theorem principalSystem_commutes (k : Nat) : Commutes (principalSystem f g p k) :=
  extendOnImage_commutes _ (embedding_inj f g k) (embedding_step f g k) _ (hp k)

include hp in
theorem principalSystem_sg (k : Nat) (kp : 0<k) :
    sg (principalSystem f g p) k=sg p k := by
  refine extension_sg (embedding f g) (embedding_inj f g) (embedding_step f g) ?_
    p hp (principalSystem f g p) kp ?_ ?_
  · have e : Basis.count D 0=0 := by
      unfold Basis.count Basis.vertices
      simp
    rw [e]; omega
  · intro j jp jh x
    exact onImage_on _ (embedding_inj f g j) (p j).act x
  · intro j jp jh y no
    exact onImage_out (embedding f g j) (p j).act y no

theorem principalSystem_outside (k : Nat) (kh : k≤h) (x : Index M k)
    (hit : ¬Avoids o (code f (OrbitCount.decode M k x).val)) :
    (principalSystem f g p k).act x=x :=
  onImage_out (embedding f g k) (p k).act x (fun y he=>hit ((embedding_image f g k kh x).mp ⟨y,he⟩))

theorem principalSystem_inside (k : Nat) (x : Points (Basis.count D k) k) :
    (principalSystem f g p k).act (embedding f g k x)=embedding f g k ((p k).act x) :=
  onImage_on _ (embedding_inj f g k) (p k).act x

#print axioms embedding_image
#print axioms principalSystem_sg
end
end SFTDimension.PhaseSupply.Inventory
