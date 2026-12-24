import SFTDimension.StreamAction

/-!
The board consists of finitely supported streams. A polynomial word acts
causally, so its board action determines its action on arbitrary streams
by truncation at each output degree.
-/
namespace SFTDimension.Stream
open LayerSymbol Whitehead Precision

variable {d : Nat}

private def trunc (n : Nat) (z : Fin d → Nat → Int) : M d :=
  ⟨fun m i => if m ≤ n then z i m else 0, n, fun m hm => by
    funext i
    exact if_neg (by omega)⟩

private def boardAt (z : Poly.V (Idx d)) (n : Nat) : Board d :=
  ⟨trunc n (fun i => z (.old i)), trunc n (fun _ => z .a), trunc n (fun _ => z .b)⟩

private theorem agrees (z : Poly.V (Idx d)) (n : Nat) :
    Poly.Same n (code (boardAt z n)) z := by
  intro i m h
  cases i <;> exact if_pos h

theorem faithful {u v : Word d} (e : run u = run v) (z : Poly.V (Idx d)) :
    u.act z = v.act z := by
  funext i n
  have a := agrees z n
  rw [← Poly.same_act u a i n (Nat.le_refl n), ← Poly.same_act v a i n (Nat.le_refl n),
    ← run_code, ← run_code, e]

theorem initial {k : Nat} {u v : Word d} (hu : Delayed k (run u).f)
    (hv : Delayed k (run v).f) (h : 0 < k) : Poly.Rel 0 false u v := by
  apply Poly.initial
  intro z i
  have a := agrees z 0
  rw [← Poly.same_act u a i 0 (Nat.le_refl 0), ← Poly.same_act v a i 0 (Nat.le_refl 0),
    low_run hu _ _ _ h, low_run hv _ _ _ h]

end SFTDimension.Stream
