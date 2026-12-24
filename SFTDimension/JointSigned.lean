import SFTDimension.FilteredDecision
import SFTDimension.BridgeTransport

/-!
One word for every component. The program takes finite shift equivalences
and a finite list of simultaneous changes. It computes a successful tuple
of shift equivalences or excludes every word in these changes. The test
concerns periodic actions. Its positive extension hypothesis appears only
in the final path statement.
-/
namespace SFTDimension.JointSigned
open Signed Signed.Effective Signed.DenseImage ImplicitOrbit OrbitCount

variable {a b c : Nat} {X : Mat a a} {Y : Mat b b} {Z : Mat c c}
def comp (s : Data X Y) (t : Data Y Z) : Data X Z :=
  ⟨s.P.thenM t.P,t.Q.thenM s.Q,s.k+t.k,s.l+t.l,by
    rw [show s.k+t.k+(s.l+t.l) = s.k+s.l+(t.k+t.l) by omega]
    exact BridgeTransport.compose_se s.h t.h⟩

theorem comp_act (s : Data X Y) (t : Data Y Z) :
    (comp s t).iso.act = (s.iso.thenIso t.iso).act := by
  funext x
  obtain ⟨m,z,rfl⟩ := Dim.stage_surj x
  exact ((map_rep _ (comp s t).h.forward (comp s t).k) m z).trans
    (((map_rep _ s.h.forward s.k).comp (map_rep _ t.h.forward t.k)) m z).symm

def ident (X : Mat a a) : Data X X :=
  ⟨Mat.id _,Mat.id _,0,0,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem id_act (X : Mat a a) : (ident X).iso.act = id := by
  funext x
  obtain ⟨m,z,rfl⟩ := Dim.stage_surj x
  exact map_rep _ (ident X).h.forward (ident X).k m z

theorem stable {u v : Iso X X} (h : Agree u v) (t : Iso X Y) :
    Agree (u.thenIso t) (v.thenIso t) := by
  intro i g
  have pi : 0 < i := by have := g.1; omega
  rw [chi_comp _ _ pi,chi_comp _ _ pi,h i g]

theorem same_compatible (ha : Primitive X) (hb : Primitive Y)
    (u v : Data X Y) (r : Agree u.iso v.iso) :
    Compatible u.iso → Compatible v.iso := by
  intro h
  by_cases sm : Unmarked.tiny X = true
  · have eq := Unmarked.tiny_dim sm
    subst a
    have hh := Unmarked.tiny_one.mp sm
    subst X
    exact path_compatible (U := v.iso)
      (FullRange.transfer (by decide : 0 < 1) (.refl _) (Little.singleton hb v.h.flip).1 v.iso)
  obtain ⟨s,p,k⟩ := h
  refine ⟨s,p,fun i hi z => ?_⟩
  have lt : i < (counts X).length :=
    Nat.lt_of_not_ge (fun e => (Nat.ne_of_gt (Unmarked.tail ha sm [] i hi e)) z)
  exact (r i ⟨hi,lt,z⟩).symm.trans (k i hi z)

structure Inputs (n : Nat) where
  d : Fin n → Nat
  e : Fin n → Nat
  A : ∀ i, Mat (d i) (d i)
  B : ∀ i, Mat (e i) (e i)
  a : ∀ i, Primitive (A i)
  b : ∀ i, Primitive (B i)
  seed : ∀ i, Data (A i) (B i)

variable {n : Nat} {D : Inputs n}

structure Change (D : Inputs n) where
  atBlock : ∀ i, Data (D.A i) (D.A i)

instance : One (Change D) := ⟨⟨fun i => ident (D.A i)⟩⟩
instance : Mul (Change D) := ⟨fun x y => ⟨fun i => comp (x.atBlock i) (y.atBlock i)⟩⟩

def candidate (x : Change D) (i : Fin n) := comp (x.atBlock i) (D.seed i)

def condition (x : Change D) : Prop :=
  ∀ i, PeriodicMatch (count (D.A i)) (chi (candidate x i).iso)

def equivalent (x y : Change D) :=
  ∀ i, Agree (x.atBlock i).iso (y.atBlock i).iso

def states (D : Inputs n) : Action (Change D) where
  rel := equivalent
  equiv := ⟨fun _ _ => eqv.refl _,fun p i => eqv.symm (p i),fun p q i => eqv.trans (p i) (q i)⟩
  finite := by
    letI : Inhabited (Change D) := ⟨1⟩
    obtain ⟨l,h⟩ := joint (List.finRange n)
      (fun i (x y : Change D) => Agree (x.atBlock i).iso (y.atBlock i).iso)
      (fun i => (finite (Iso.ident (D.A i))).pull eqv (fun x : Change D => (x.atBlock i).iso))
      (fun _ => ⟨fun _ => eqv.refl _,fun p => eqv.symm p,fun p q => eqv.trans p q⟩)
    refine ⟨l,fun x => ?_⟩
    obtain ⟨y,m,r⟩ := h x
    exact ⟨y,m,fun i => r i (List.mem_finRange i)⟩
  right := by
    intro x y p z i j g
    have hj : 0 < j := by have := g.1; omega
    change chi (comp (x.atBlock i) (z.atBlock i)).iso j =
      chi (comp (y.atBlock i) (z.atBlock i)).iso j
    rw [chi_ext _ _ (comp_act ..) hj,chi_ext _ _ (comp_act (y.atBlock i) _) hj]
    exact stable (p i) _ j g

variable (l : List (Change D))

def program : Program (Change D) where
  letters := l
  same x y := (List.finRange n).all fun i =>
    (Data.gaps (D.A i)).all fun j => decide
      (Decision.Table.digit (x.atBlock i).row j = Decision.Table.digit (y.atBlock i).row j)
  hit x := (List.finRange n).all fun i => Effective.test (candidate x i).h

theorem hits (x : Change D) : (program l).hit x = true ↔ condition x := by
  simp only [program,condition,List.all_eq_true,List.mem_finRange,forall_const]
  exact forall_congr' (fun i => Effective.exact _ (D.a i) (D.b i))

theorem agrees {x y : Change D} (r : equivalent x y) :
    condition x → condition y := by
  intro h i
  have cmp : Agree (candidate x i).iso (candidate y i).iso := by
    intro j g
    have hj : 0 < j := by have := g.1; omega
    unfold candidate
    rw [chi_ext _ _ (comp_act ..) hj,chi_ext _ _ (comp_act (y.atBlock i) _) hj]
    exact stable (r i) _ j g
  have eq (z : Change D) := periodicMatch_iff (count (D.A i)) (chi (candidate z i).iso)
    (fun j hj => chi_bound _ (by omega))
  exact (eq y).mpr (same_compatible (D.a i) (D.b i) _ _ cmp ((eq x).mp (h i)))

theorem correct : Correct (states D) (program l) := by
  constructor
  · intro x y
    simp only [program,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq,
      mem_gaps,states,equivalent,Agree]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    exact forall_congr' (fun g => by rw [Data.read _ g.1 g.2.1,Data.read _ g.1 g.2.1])
  · intro x y r
    rw [Bool.eq_iff_iff,hits,hits]
    exact ⟨agrees r,agrees ((states D).equiv.symm r)⟩

def run := solve (program l) (correct l)

theorem word_iff : (run l).isSome = true ↔ ∃ x, Generated l x ∧ condition x := by
  constructor
  · intro h
    obtain ⟨x,p⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a,b⟩ := sound (correct l) p
    exact ⟨x,a,(hits l x).mp b⟩
  · rintro ⟨x,m,h⟩
    let k := ReturnDecision.first (closes (program l)) (eventual (correct l)) 0 (by intros; omega)
    obtain ⟨y,hy,r⟩ := covers (correct l) k.property m
    exact List.find?_isSome.mpr ⟨y,hy,(hits l y).mpr (agrees r h)⟩

/-- This correspondence is a hypothesis in the proof, not data used by run.
In particular arbitrary choices of delays in the presentations are harmless. -/
structure Restriction (D : Inputs n) (G : Type) [Mul G] [One G] where
  read : G → Change D
  unit : ∀ i, ((read 1).atBlock i).iso.act = id
  mul : ∀ x y i, ((read (x*y)).atBlock i).iso.act =
    (((read x).atBlock i).iso.thenIso ((read y).atBlock i).iso).act

variable {G : Type} [Mul G] [One G] (p : Restriction D G) (s : List G)

def Matches (p : Restriction D G) (x : Change D) (g : G) :=
  ∀ i, (x.atBlock i).iso.act = ((p.read g).atBlock i).iso.act

structure Encoded : Prop where
  all : ∀ g ∈ s, ∃ x ∈ l, Matches p x g
  real : ∀ x ∈ l, ∃ g, Matches p x g

theorem unit_matches : Matches p 1 1 := fun i => (id_act (D.A i)).trans (p.unit i).symm

theorem mul_matches {x y : Change D} {a b : G} (h : Matches p x a) (k : Matches p y b) :
    Matches p (x*y) (a*b) := by
  intro i
  rw [p.mul]
  change (comp (x.atBlock i) (y.atBlock i)).iso.act = _
  rw [comp_act]
  simp only [Iso.thenIso,h i,k i]

theorem eqv_matches {x : Change D} {a : G} (h : Matches p x a) :
    equivalent x (p.read a) :=
  fun i j g => chi_ext _ _ (h i) (by have := g.1; omega)

theorem real_word (e : Encoded l p s) {x : Change D} (h : Generated l x) :
    ∃ a : G, Matches p x a := by
  induction h with
  | unit => exact ⟨1,unit_matches p⟩
  | next _ m ih =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,r⟩ := e.real _ m
    exact ⟨a*b,mul_matches p t r⟩

theorem lift_word (e : Encoded l p s) {a : G} (h : Generated s a) :
    ∃ x : Change D, Generated l x ∧ Matches p x a := by
  induction h with
  | unit => exact ⟨1,.unit,unit_matches p⟩
  | next _ m ih =>
    obtain ⟨x,hx,t⟩ := ih
    obtain ⟨y,hy,r⟩ := e.all _ m
    exact ⟨x*y,.next hx hy,mul_matches p t r⟩

def quotient : Congruence G where
  rel x y := equivalent (p.read x) (p.read y)
  equiv := ⟨fun _ => (states D).equiv.refl _,fun r => (states D).equiv.symm r,
    fun r t => (states D).equiv.trans r t⟩
  finite := (states D).finite.pull (states D).equiv p.read
  mul := by
    intro x y z w a b i j g
    have hj : 0 < j := by have := g.1; omega
    rw [chi_ext _ _ (p.mul x z i) hj,chi_ext _ _ (p.mul y w i) hj,
      chi_comp _ _ hj,chi_comp _ _ hj,a i j g,b i j g]

/-- Joint signed feasibility for the whole parameter group from a
finite generating set only in the sense of finite quotients. -/
theorem parameter_iff (e : Encoded l p s) (d : Dense s) :
    (run l).isSome = true ↔ ∃ g, condition (p.read g) := by
  rw [word_iff]
  constructor
  · rintro ⟨x,m,h⟩
    obtain ⟨a,t⟩ := real_word l p s e m
    exact ⟨a,agrees (eqv_matches p t) h⟩
  · rintro ⟨g,h⟩
    obtain ⟨a,m,t⟩ := d (quotient p) g
    obtain ⟨x,hx,r⟩ := lift_word l p s e m
    exact ⟨x,hx,agrees ((states D).equiv.symm (eqv_matches p r)) (agrees t h)⟩

def realizes (x : Change D) :=
  ∀ i, Path (D.A i) (D.B i) (candidate x i).iso.act

theorem no_extension (e : Encoded l p s) (d : Dense s) (h : run l = none) :
    ¬ ∃ g, realizes (p.read g) := by
  rintro ⟨g,r⟩
  have yes := (parameter_iff l p s e d).mpr ⟨g,fun i => necessity _ _ _ (r i)⟩
  rw [h] at yes
  contradiction

theorem path_iff (e : Encoded l p s) (d : Dense s)
    (pos : ∀ i, Descent (D.A i) (D.B i)) :
    (run l).isSome = true ↔ ∃ g, realizes (p.read g) := by
  rw [parameter_iff l p s e d]
  exact exists_congr fun _ => forall_congr' fun i => (prescribed_iff (pos i) _).symm

open FilteredRadical

theorem filtered_iff {E : Type} [Lean.Grind.Ring E] (F : Filtration E) (z : List (U E))
    (h : F.Projects z) (r : Restriction D (U E))
    (e : Encoded l r (FilteredOrbit.alphabet (z ++ F.radical))) :
    (run l).isSome = true ↔ ∃ g, condition (r.read g) :=
  parameter_iff l r _ e (FilteredOrbit.dense F z h)

end SFTDimension.JointSigned
