import SFTDimension.Rectangle
/-!
The actual labelled alphabet of an elementary positive forward expansion.
Every letter except c survives, and every valid successor of c becomes
one letter representing a pair. The enumeration is canonical per edge.
-/
namespace SFTDimension.Rectangle

variable {d : Nat}

structure Letter (A : Counts d) where
  edge : Edge d
  idx : Nat
  ok : (idx : Int) < A edge
  deriving DecidableEq

variable {A : Counts d}

def changed (c : Letter A) : Counts d := fun j => A j + change A c.edge j

inductive Bundle (c : Letter A) where
  | single (x : Letter A) (ne : x ≠ c)
  | pair (y : Letter A) (link : c.edge.dst = y.edge.src)
  deriving DecidableEq

def Bundle.edge {c : Letter A} : Bundle c → Edge d
  | .single x _ => x.edge
  | .pair y _ => ⟨c.edge.src, y.edge.dst, c.edge.extra + 1 + y.edge.extra⟩


theorem Letter.ext {x y : Letter A} (he : x.edge = y.edge) (hi : x.idx = y.idx) :
    x = y := by
  cases x; cases y
  simp_all

theorem Edge.ext {x y : Edge d} (hs : x.src = y.src) (ht : x.dst = y.dst)
    (hn : x.extra = y.extra) : x = y := by
  cases x; cases y
  simp_all

theorem changed_self (c : Letter A) : changed c c.edge = A c.edge - 1 := by
  simp [changed,change,produce]; omega

theorem changed_other (c : Letter A) (j : Edge d) (hj : c.edge ≠ j) :
    changed c j = A j + produce A c.edge j := by
  simp [changed,change,hj]

def position {c : Letter A} : Bundle c → Nat
  | .single x _ => if c.edge = x.edge ∧ c.idx < x.idx then x.idx-1 else x.idx
  | .pair y _ =>
    (A ⟨c.edge.src,y.edge.dst,c.edge.extra+1+y.edge.extra⟩).toNat + y.idx

theorem pair_produce (c y : Letter A) (link : c.edge.dst = y.edge.src) :
    produce A c.edge (Bundle.pair y link).edge = A y.edge := by
  simp only [produce, Bundle.edge, true_and, if_pos (show c.edge.extra <
    c.edge.extra+1+y.edge.extra by omega)]
  apply congrArg A
  exact Edge.ext link rfl (by dsimp; omega)

theorem position_valid {c : Letter A} (h : Good A) (b : Bundle c) :
    (position b : Int) < changed c b.edge := by
  cases b with
  | single x ne =>
    simp only [position,Bundle.edge]
    have hx := x.ok
    by_cases he : c.edge = x.edge
    · have hne : c.idx ≠ x.idx := fun hi => ne (Letter.ext he hi).symm
      have hh := c.ok
      rw [← he] at hx ⊢
      rw [changed_self]
      simp only [true_and]; split <;> omega
    · rw [changed_other _ _ he, if_neg (by simp [he])]
      have hp : 0 ≤ produce A c.edge x.edge := by
        unfold produce
        split
        · apply h
        · omega
      omega
  | pair y link =>
    have hg : c.edge ≠ (Bundle.pair y link).edge := by
      intro he
      have hi := congrArg Edge.extra he
      simp only [Bundle.edge] at hi
      omega
    rw [changed_other _ _ hg,pair_produce]
    have hy := y.ok
    have := h (Bundle.pair y link).edge
    simp only [position,Bundle.edge] at *
    omega

def encode {c : Letter A} (h : Good A) (b : Bundle c) : Letter (changed c) :=
  ⟨b.edge,position b, position_valid h b⟩

theorem encode_edge {c : Letter A} (h : Good A) (b : Bundle c) :
    (encode h b).edge = b.edge := rfl


private theorem extension (c : Letter A) (z : Letter (changed c))
    (he : ¬ c.edge = z.edge) (hz : ¬ (z.idx : Int) < A z.edge) :
    c.edge.src = z.edge.src ∧ c.edge.extra < z.edge.extra ∧
    ((((z.idx : Int)-A z.edge).toNat : Nat) : Int) <
      A ⟨c.edge.dst,z.edge.dst,z.edge.extra-c.edge.extra-1⟩ := by
  have hh := z.ok
  rw [changed_other _ _ he,produce] at hh
  split at hh
  next h => exact ⟨h.1,h.2,by omega⟩
  next => omega

def decode (c : Letter A) (z : Letter (changed c)) : Bundle c :=
  if he : c.edge = z.edge then
    .single ⟨z.edge, if z.idx < c.idx then z.idx else z.idx + 1, by
      have hh := z.ok
      rw [← he,changed_self] at hh
      rw [← he]
      split <;> omega⟩ (by
        intro h
        have hi := congrArg Letter.idx h
        simp only at hi
        split at hi <;> omega)
  else if hz : (z.idx : Int) < A z.edge then
    .single ⟨z.edge,z.idx,hz⟩ (by intro h; exact he (congrArg Letter.edge h.symm))
  else
    .pair ⟨⟨c.edge.dst,z.edge.dst,z.edge.extra-c.edge.extra-1⟩,
      ((z.idx : Int)-A z.edge).toNat, (extension c z he hz).2.2⟩ rfl

theorem decode_edge (c : Letter A) (z : Letter (changed c)) :
    (decode c z).edge = z.edge := by
  unfold decode
  split
  · rfl
  next he =>
    split
    · rfl
    next hz =>
      obtain ⟨h1,h2,_⟩ := extension c z he hz
      exact Edge.ext h1 rfl (by dsimp [Bundle.edge]; omega)

theorem encode_decode (h : Good A) (c : Letter A) (z : Letter (changed c)) :
    encode h (decode c z) = z := by
  apply Letter.ext (decode_edge c z)
  change position (decode c z) = z.idx
  unfold decode
  split
  next he =>
    simp only [position,he,true_and]
    split <;> split <;> omega
  next he =>
    split
    · simp [position, he]
    next hz =>
      obtain ⟨h1,h2,_⟩ := extension c z he hz
      have heq : (⟨c.edge.src,z.edge.dst,c.edge.extra+1+(z.edge.extra-c.edge.extra-1)⟩ :
          Edge d) = z.edge := Edge.ext h1 rfl (by dsimp; omega)
      simp only [position, heq]
      have := h z.edge
      omega


theorem single_pair_ne {c : Letter A} (h : Good A) (x y : Letter A)
    (ne : x ≠ c) (link : c.edge.dst = y.edge.src) :
    encode h (.single x ne) ≠ encode h (.pair y link) := by
  intro e
  have he := congrArg Letter.edge e
  have hi := congrArg Letter.idx e
  have hx := x.ok
  simp only [encode,Bundle.edge,position] at he hi
  rw [he] at hx
  split at hi <;> omega

theorem encode_injective {c : Letter A} (h : Good A) {b b' : Bundle c}
    (e : encode h b = encode h b') : b = b' := by
  have he := congrArg Letter.edge e
  have hi := congrArg Letter.idx e
  cases b with
  | single x ne =>
    cases b' with
    | pair y link => exact False.elim (single_pair_ne h x y ne link e)
    | single y ne' =>
      have he' : x.edge = y.edge := he
      simp only [encode,position,he'] at hi
      have hh : x.idx = y.idx := by
        by_cases hc : c.edge = y.edge
        · have hx : x.idx ≠ c.idx := fun h' => ne (Letter.ext (he'.trans hc.symm) h')
          have hy : y.idx ≠ c.idx := fun h' => ne' (Letter.ext hc.symm h')
          simp only [hc,true_and] at hi
          split at hi <;> split at hi <;> omega
        · simpa [hc] using hi
      have := Letter.ext he' hh
      subst y; rfl
  | pair x link =>
    cases b' with
    | single y ne => exact False.elim (single_pair_ne h y x ne link e.symm)
    | pair y link' =>
      simp only [encode, Bundle.edge, position] at hi he
      rw [he] at hi
      have hdst := congrArg Edge.dst he
      have hlen := congrArg Edge.extra he
      simp only at hlen
      have ee : x.edge = y.edge := Edge.ext (link.symm.trans link') hdst (by omega)
      have := Letter.ext ee (by omega)
      subst y; rfl

theorem decode_encode {c : Letter A} (h : Good A) (b : Bundle c) :
    decode c (encode h b) = b :=
  encode_injective h (encode_decode h c (encode h b))

end SFTDimension.Rectangle

