import SFTDimension.FlagTriangle
import SFTDimension.FlagSign

/-! Composition, reversal, and nilpotence through the two projections.
The nilpotent condition is imposed once on the triangular loop. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective MultiBridgeImage ClockTrace.Summand

variable {d e r f i j : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}
  {A : Mat i i} {B : Mat i j} {C : Mat j j}
  {u : Transport (integral (upper P X H)) (integral (upper Q Y G))}
  {v : Transport (integral (upper Q Y G)) (integral (upper A B C))}

private theorem teq {M : ZMat d d} {N : ZMat r r} {a b : Transport M N}
    (l : a.R = b.R) (k : a.S = b.S) (p : a.k = b.k) (q : a.l = b.l) : a = b := by
  cases a; cases b
  simp only at l k p q
  subst_vars
  rfl

theorem Preserves.source_comp (h : Preserves u) (g : Preserves v) :
    (h.comp g).source = h.source.comp g.source :=
  teq (src_mul g.1 u.R) (src_mul h.2 v.S) rfl rfl

theorem Preserves.sink_comp (h : Preserves u) (g : Preserves v) :
    (h.comp g).sink = h.sink.comp g.sink :=
  teq (dst_mul h.1 v.R) (dst_mul g.2 u.S) rfl rfl

theorem Preserves.source_flip (h : Preserves u) : h.flip.source = h.source.flip := rfl
theorem Preserves.sink_flip (h : Preserves u) : h.flip.sink = h.sink.flip := rfl

variable {a : Transport (integral (upper P X H)) (integral (upper P X H))}

theorem Preserves.err_top (h : Preserves a) (x : Vec (d+e)) :
    top (errorMap a x) = errorMap h.source (top x) := by
  funext k
  change top (upper P X H (a.R x)) k - top ((integral (upper P X H)).iter (a.k+1) x) k =
    P (src a.R (top x)) k - (integral P).iter (a.k+1) (top x) k
  rw [ZMat.iter_integral,ZMat.iter_integral,power_upper]
  simp only [integral,upper,top_cat,h.1.upstream]

theorem Preserves.err_down (h : Preserves a) (y : Vec e) :
    errorMap a (dn d e y) = dn d e (errorMap h.sink y) := by
  change (fun k => upper P X H (a.R (dn d e y)) k -
    (integral (upper P X H)).iter (a.k+1) (dn d e y) k) =
    dn d e (fun k => H (dst a.R y) k - (integral H).iter (a.k+1) y k)
  rw [ZMat.iter_integral,ZMat.iter_integral,power_upper,h.1.downstream]
  funext k
  simp only [integral,upper,top_dn,bot_dn,Mat.zero,Int.zero_add]
  cases k using Fin.addCases <;> simp [dn,cat]

theorem Preserves.source_nil (h : Preserves a) (n : a.NilError) : h.source.NilError := by
  obtain ⟨m,hm⟩ := n
  have act (i : Nat) (x : Vec (d+e)) :
      top ((errorMap a).iter i x) = (errorMap h.source).iter i (top x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change top (errorMap a ((errorMap a).iter i x)) = _
      rw [h.err_top,ih]; rfl
  refine ⟨m,fun x => ?_⟩
  have t := act m (up d e x)
  rw [top_up,hm] at t
  exact t.symm

theorem Preserves.sink_nil (h : Preserves a) (n : a.NilError) : h.sink.NilError := by
  obtain ⟨m,hm⟩ := n
  have act (i : Nat) (x : Vec e) :
      (errorMap a).iter i (dn d e x) = dn d e ((errorMap h.sink).iter i x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change errorMap a ((errorMap a).iter i (dn d e x)) = _
      rw [ih,h.err_down]; rfl
  refine ⟨m,fun x => ?_⟩
  have t := congrArg (bot (d:=d) (e:=e)) (act m x)
  rw [bot_dn,hm] at t
  exact t.symm

#print axioms Preserves.source_nil
#print axioms Preserves.sink_nil
end SFTDimension.FlagTriangle
