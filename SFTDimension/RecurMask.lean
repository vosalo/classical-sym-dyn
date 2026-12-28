import SFTDimension.WatchFinal

/-! Masked signed transfer with recurrence on the downstream graph.
Give each inactive vertex an isolated loop and an initial edge. Projection
then transports the singleton moves back to the original graph. -/
namespace SFTDimension.Shear.Recur
open Bipartite Bridge BridgeTransport BridgeGrowth Signed Components
variable {d e : Nat} {b : Fin e → Bool} {P : Mat d d} {G H : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

private theorem map_moves (R : Mat e e) (h : ∀ v, R (H v) = G (R v))
    (m : Moves P H X Y T) :
    Moves P G (X.thenM R) (Y.thenM R) (T.mul (integral R)) := by
  induction m with
  | refl X =>
    change Moves P G _ _ (integral ((zero d e).thenM R))
    rw [zero_times]
    exact .refl _
  | plus C D =>
    have dist (V : Mat d e) : (plus C V).thenM R = plus (C.thenM R) (V.thenM R) :=
      Mat.ext (funext fun x => funext (R.add (C x) (V x)))
    have eq : (D.thenM H).thenM R = (D.thenM R).thenM G :=
      Mat.ext (funext fun x => h (D x))
    rw [dist,dist,eq]
    exact .plus _ (D.thenM R)
  | @symm _ _ S _ ih =>
    rw [show (zneg S).mul (integral R) = zneg (S.mul (integral R)) from
      ZMat.ext (funext fun x => funext (R.neg (S x)))]
    exact ih.symm
  | @trans _ _ _ S V _ _ ih jh =>
    rw [show (zadd S V).mul (integral R) = zadd (S.mul (integral R)) (V.mul (integral R)) from
      ZMat.ext (funext fun x => funext (R.add (S x) (V x)))]
    exact ih.trans jh

private def loops (b : Fin e → Bool) (G : Mat e e) :=
  plus ((project b true).thenM G) (project b false)

private theorem active_row {i : Fin e} (a : b i = true) :
    loops b G (unitVec i) = G (unitVec i) := by
  funext j
  simp [loops,plus,Mat.thenM,project_unit,a]

private theorem recurrent (cl : Closed b G) (g : ∀ i, Reach G i i) :
    ∀ i, Reach (loops b G) i i := by
  have lift {i j : Fin e} (r : Reach G i j) (a : b i = true) :
      Reach (loops b G) i j := by
    induction r with
    | edge h =>
      apply Route.edge
      simpa only [mult,active_row a] using h
    | step h m _ ih =>
      apply Route.step _ m (ih (cl _ _ a h))
      simpa only [mult,active_row a] using h
  intro i
  cases a : b i with
  | true => exact lift (g i) a
  | false =>
    apply Route.edge
    simp [mult,loops,plus,Mat.thenM,project_unit,a,unitVec]

private theorem commute (cl : Closed b G) :
    ∀ v, project b true (loops b G v) = G (project b true v) := by
  change ∀ v, ((loops b G).thenM (project b true)) v = ((project b true).thenM G) v
  apply Mat.by_rows
  intro i
  cases a : b i with
  | false =>
    funext j
    simp only [Mat.thenM,loops,plus,project_unit,a]
    cases c : b j <;> by_cases k : i = j <;> simp_all [project,unitVec]
  | true =>
    simp only [Mat.thenM,active_row a,project_unit,a,if_true]
    funext j
    cases t : b j with
    | true => simp [project,t]
    | false =>
      have u : mult G i j = 0 := Nat.eq_zero_of_not_pos fun p =>
        Bool.false_ne_true (t.symm.trans (cl i j a p))
      simp [project,t,← mult_cast G i j,u]

private def seed (b : Fin e → Bool) : Mat 1 e :=
  matrix fun _ j => if b j then 0 else 1

private theorem recover {V : Mat 1 e} (s : ∀ i j, b j = false → mult V i j = 0) :
    (plus V (seed b)).thenM (project b true) = V := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  change (if b j = true then V (unitVec i) j + seed b (unitVec i) j else 0) = _
  rw [← mult_cast V i j,← mult_cast (seed b) i j]
  cases a : b j <;> simp [seed,a,s i j]

private theorem rooted {V : Mat 1 e} (cl : Closed b G) (x : Hits b V G)
    (s : ∀ i j, b j = false → mult V i j = 0) :
    Rooted (Mat.id 1) (plus V (seed b)) (loops b G) := by
  intro j
  cases a : b j with
  | false =>
    refine ⟨0,0,?_⟩
    change 0 < mult (plus V (seed b)) 0 j
    have t := mult_cast V 0 j
    have u := mult_cast (seed b) 0 j
    simp [seed,a] at u
    change 0 < (V (unitVec 0) j + seed b (unitVec 0) j).toNat
    unfold seed
    omega
  | true =>
    obtain ⟨n,i,w⟩ := x j a
    refine ⟨n,i,?_⟩
    have f := Dim.commute_pow _ (commute cl) n (plus V (seed b) (unitVec i))
    have r : project b true (plus V (seed b) (unitVec i)) = V (unitVec i) :=
      congrArg (fun M : Mat 1 e => M (unitVec i)) (recover s)
    rw [r] at f
    have y := congrFun f j
    simp only [project,a,if_true] at y
    simpa only [mult,Mat.thenM,y] using w

theorem singleton_on {X Y : Mat 1 e} {T : ZMat 1 e}
    (cl : Closed b G) (g : ∀ i, Reach G i i)
    (x : Hits b X G) (y : Hits b Y G) (s : ∀ i j, b j = false → T.entry i j = 0)
    (h : Balanced (Mat.id 1) G X Y T) (sx : ∀ i j, b j = false → mult X i j = 0)
    (sy : ∀ i j, b j = false → mult Y i j = 0) :
    Moves (Mat.id 1) G X Y T := by
  have pt (v) : project b true (T v) = T v := by
    funext j
    cases a : b j with
    | true => simp [project,a]
    | false => simp [project,a,Limited.apply s v j a]
  have bal : Balanced (Mat.id 1) (loops b G) (plus X (seed b)) (plus Y (seed b)) T := by
    intro v j
    have z : project b false (T v) j = 0 := by
      cases a : b j with
      | true => simp [project,a]
      | false => simp [project,a,Limited.apply s v j a]
    simp only [loops,plus,Mat.thenM,pt,z,h v j]
    omega
  have m := Watch.singleton_moves (recurrent cl g) (rooted cl x sx) (rooted cl y sy) bal
  have t := map_moves _ (commute cl) m
  rw [recover sx,recover sy,show T.mul (integral (project b true)) = T from
    ZMat.ext (funext pt)] at t
  exact t

theorem mask_transfer (p : Primitive P) (cl : Closed b G) (g : ∀ i, Reach G i i)
    (x : Hits b X G) (y : Hits b Y G) (s : ∀ i j, b j = false → T.entry i j = 0)
    (h : Balanced P G X Y T) (sx : ∀ i j, b j = false → mult X i j = 0)
    (sy : ∀ i j, b j = false → mult Y i j = 0) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  by_cases br : Branching P
  · exact filledOn cl p br x y s h (limited_of_mult sx) (limited_of_mult sy)
  obtain ⟨rfl,rfl⟩ := no_branching p br
  exact (singleton_on cl g x y s h sx sy).attains

#print axioms mask_transfer
end SFTDimension.Shear.Recur
