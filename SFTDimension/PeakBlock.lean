import SFTDimension.PeakMoves

/-! Compile a checked move list to the normalized time-one code and
both of its exact matrix products. The forward code has delay zero.
The inverse incurs one delay for each elementary regrouping. -/
namespace SFTDimension.Peak
open PeriodicAction PlaqueAction

structure Chain (x y : Node) (k : Nat) where
  code : BlockIso x.M y.M
  P : Mat x.n y.n
  Q : Mat y.n x.n
  radii : code.m = k ∧ code.n = k
  pair : PairedProduct x.M y.M P Q k
  forward : Represents (canonical code) P 0
  backward : Represents (canonical code.flip) Q k

namespace Chain
variable {x y : Node} {k : Nat}

def nil (x : Node) : Chain x x 0 where
  code := .ident x.M
  P := Mat.id x.n
  Q := Mat.id x.n
  radii := ⟨rfl,rfl⟩
  pair := .nil _
  forward := by rw [canonical_ident]; exact fun _ _ => rfl
  backward := by
    change Represents (canonical (BlockIso.ident x.M)) _ _
    rw [canonical_ident]
    exact fun _ _ => rfl

def cons (t : Move) (w : Chain (dst t) y k) : Chain (src t) y (k+1) :=
  let step : SE (src t).M (dst t).M t.R t.S 1 := elementary_of_factors t.R t.S rfl rfl
  { code := (slide step).thenIso w.code
    P := t.R.thenM w.P
    Q := w.Q.thenM t.S
    radii := by
      change 1 + w.code.m = k+1 ∧ w.code.n + 1 = k+1
      rw [w.radii.1,w.radii.2,Nat.add_comm 1]
      exact ⟨rfl,rfl⟩
    pair := by
      rw [Nat.add_comm k 1]
      exact (PairedProduct.edge step).append w.pair
    forward := by
      rw [canonical_comp]
      have h : Represents (canonical (slide step)) t.R 0 := by
        rw [canonical_eq (u:=Dim.map t.R step.forward) ⟨_,.edge step,rfl⟩]
        exact map_rep t.R step.forward 0
      exact h.comp w.forward
    backward := by
      change Represents (canonical (w.code.flip.thenIso (slide step).flip)) _ _
      rw [canonical_comp]
      have h : Represents (canonical (slide step).flip) t.S 1 := by
        rw [canonical_eq (u:=Dim.delay ∘ Dim.map t.S step.backward) ⟨_,.back step,rfl⟩]
        exact map_rep t.S step.backward 1
      exact w.backward.comp h }

end Chain

def compile : (l : List Move) → (x y : Node) → check src dst x y l = true → Chain x y l.length
  | [], x, y, h => by
    have e : x = y := of_decide_eq_true h
    subst y
    exact .nil _
  | t :: l, x, y, h => by
    have p : src t = x ∧ check src dst (dst t) y l = true := by
      simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using h
    have e := p.1
    subst x
    exact .cons t (compile l (dst t) y p.2)

variable {x y : Node} (l : List Move) (h : check src dst x y l = true)

def block : BlockIso x.M y.M := (compile l x y h).code

def forward : Mat x.n y.n := (compile l x y h).P

def reverse : Mat y.n x.n := (compile l x y h).Q

theorem block_radii : (block l h).m = l.length ∧ (block l h).n = l.length :=
  (compile l x y h).radii

theorem block_pair : PairedProduct x.M y.M (forward l h) (reverse l h) l.length :=
  (compile l x y h).pair

theorem block_forward : Represents (canonical (block l h)) (forward l h) 0 :=
  (compile l x y h).forward

theorem block_reverse : Represents (canonical (block l h).flip) (reverse l h) l.length :=
  (compile l x y h).backward

theorem block_cons (t : Move) (p : check src dst (src t) y (t :: l) = true)
    (q : check src dst (dst t) y l = true) :
    block (t :: l) p =
      (Bipartite.elementary (R:=t.R) (S:=t.S) rfl rfl).thenIso (block l q) := by
  rfl

theorem forward_cons (t : Move) (p : check src dst (src t) y (t :: l) = true)
    (q : check src dst (dst t) y l = true) :
    forward (t :: l) p = t.R.thenM (forward l q) := by
  rfl

theorem reverse_cons (t : Move) (p : check src dst (src t) y (t :: l) = true)
    (q : check src dst (dst t) y l = true) :
    reverse (t :: l) p = (reverse l q).thenM t.S := by
  rfl

#print axioms block
#print axioms block_cons
#print axioms block_radii
#print axioms block_pair
#print axioms block_forward
#print axioms block_reverse
end SFTDimension.Peak
