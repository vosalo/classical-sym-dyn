import SFTDimension.HubTape

/-!
## Size of the binary tape reduction

A bound on actual syntax-tree nodes, counting repeated wires each time,
and an independent bound on all constants and graph addresses.
-/
namespace SFTDimension.Hub.Tape
open Circuit
variable {q w : Nat}

theorem keys_length (q w : Nat) : (keys q w).length = q*w := by
  have aux (xs : List (Fin q)) :
      (xs.flatMap fun s => (List.finRange w).map fun h => (s,h)).length = xs.length*w := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa [keys] using aux (List.finRange q)

theorem write_nodes (h : Fin w) (x : Bool) (n : Nat) :
    nodes (writeBits h x n) ≤ 17*n+1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [writeBits]
    split <;> simp only [plus,nodes,bit] <;> omega

theorem update_nodes (h : Fin w) (a : Command q) :
    nodes (update h a) ≤ 17*w+7 := by
  have := write_nodes h a.write w
  simp only [update,plus,nodes]
  omega

theorem branch_nodes (T : Control q) (s : Fin q) (h : Fin w) :
    nodes (T.branch s h) ≤ 34*w+24 := by
  have := update_nodes h (T.action s true)
  have := update_nodes h (T.action s false)
  simp only [Control.branch,bit,nodes]
  omega

theorem table_nodes (xs : Keys q w) (f : Fin q → Fin w → Circuit) (n : Nat)
    (bound : ∀ s h, nodes (f s h) ≤ n) : nodes (table f xs) ≤ xs.length * (n+6) + 1 := by
  induction xs with
  | nil => simp [table,nodes]
  | cons a xs ih =>
    obtain ⟨s,h⟩ := a
    have := bound s h
    simp only [table,nodes,List.length_cons,Nat.succ_mul]
    omega

variable (T : Control q) (c : Config q w)

theorem compiled_nodes (side : Bool) :
    nodes ((T.program c).compile side) ≤ q*w*(34*w+37)+130 := by
  have a := table_nodes (keys q w) T.branch (34*w+24) (branch_nodes T)
  have b := table_nodes (keys q w) T.observe 1 (by intros; exact Nat.le_refl _)
  rw [keys_length] at a b
  apply Nat.le_trans ((T.program c).node_bound side)
  simp only [Control.program]
  rw [show 34*w+37 = (34*w+24+6)+(1+6) by omega,Nat.mul_add (q*w)]
  omega

theorem cap_pos (q w : Nat) : 0 < cap q w := Nat.two_pow_pos _
theorem tape_cap (q w : Nat) : 2^w ≤ cap q w :=
  Nat.pow_le_pow_right (by decide) (by unfold width; omega)
theorem tag_cap (s : Fin q) (h : Fin w) : tag s h < cap q w :=
  Nat.lt_of_lt_of_le (tag_lt s h) (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

variable {L : Nat}

theorem bit_fits (hL : 2^w < L) (two : 2 < L) (i : Nat) (hi : i < w) :
    fits L (bit w i) := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hi)
  simp only [bit,fits]
  exact ⟨⟨⟨⟨trivial,hL⟩,by omega⟩,two⟩,by omega⟩

theorem write_fits (hL : 2^w < L) (two : 2 < L) (h : Fin w) (x : Bool) (n : Nat)
    (hn : n ≤ w) : fits L (writeBits h x n) := by
  induction n with
  | zero => show 0 < L; omega
  | succ n ih =>
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt (show n < w from hn))
    have tag : fits L (if n = h.val then num x.toNat else bit w n) := by
      split
      · change x.toNat < L
        cases x <;> simp <;> omega
      · exact bit_fits hL two n hn
    rw [writeBits]
    simp only [plus,fits]
    exact ⟨hL,⟨⟨hL,⟨tag,by omega,by omega⟩⟩,ih (by omega)⟩⟩

theorem update_fits (hL : cap q w < L) (two : 2 < L) (h : Fin w) (a : Command q) :
    fits L (update h a) := by
  have b := pack_bound a.state (move h a.move) (fun _ => false)
  simp only [update,plus,fits]
  exact ⟨hL,⟨⟨hL,write_fits (Nat.lt_of_le_of_lt (tape_cap _ _) hL) two _ _ _ (Nat.le_refl _)⟩,
    by omega⟩⟩

theorem table_fits (hL : cap q w < L) (f : Fin q → Fin w → Circuit) (xs : Keys q w)
    (bound : ∀ s h, fits L (f s h)) : fits L (table f xs) := by
  induction xs with
  | nil => exact Nat.lt_trans (cap_pos _ _) hL
  | cons a xs ih =>
    obtain ⟨s,h⟩ := a
    simp only [table,fits]
    exact ⟨⟨⟨trivial,Nat.lt_of_le_of_lt (tape_cap _ _) hL⟩,Nat.lt_trans (tag_cap s h) hL⟩,
      bound s h,ih⟩

theorem program_fits (hL : cap q w < L) (two : 2 < L) :
    fits L (T.program c).step ∧ fits L (T.program c).test := by
  constructor
  · apply table_fits hL
    intro s h
    exact ⟨bit_fits (Nat.lt_of_le_of_lt (tape_cap _ _) hL) two _ h.isLt,
      update_fits hL two _ _,update_fits hL two _ _⟩
  · apply table_fits hL
    intro s h
    simp only [Control.observe,fits]
    split <;> omega

def limit (q w : Nat) := 2^(2*width q w+4)

theorem compiled_fits (side : Bool) : fits (limit q w) ((T.program c).compile side) := by
  have hl : cap q w < limit q w :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have two : 2 < limit q w := by
    have : 2^4 ≤ limit q w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨ha,hb⟩ := program_fits T c hl two
  exact (T.program c).width_bound ha hb (Nat.le_refl _) side

/-- Two explicit circuits with the same number of vertices. Their graphs
are primitive and their two-sided shifts are conjugate exactly if the
tape machine accepts, without a time promise on that machine. -/
theorem reduction :
    let P := T.program c
    let G := P.machine.dag
    Gadget.N (Machine.size (width q w)) < limit q w ∧
    (∀ side, Presents (P.compile side) (G.graph side) ∧
      nodes (P.compile side) ≤ q*w*(34*w+37)+130 ∧
      fits (limit q w) (P.compile side) ∧ Primitive (G.graph side)) ∧
    (Topology.Conjugate (G.graph false) (G.graph true) ↔ T.Accepts c) :=
  ⟨Machine.address_bound _,
    fun s => ⟨(T.program c).exact_presentation s,compiled_nodes T c s,
      compiled_fits T c s,((T.program c).machine.dag.universal s).primitive⟩,
    conjugate_iff T c⟩

end SFTDimension.Hub.Tape
