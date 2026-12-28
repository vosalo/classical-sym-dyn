import SFTDimension.SignedLeftClock

/-! Auxiliary slots of a right-root comparison can be deleted from
the endpoint ranks entirely. The cost of the rectangular insertion
depends only on the short weighted arrows, so its contribution cancels
exactly with the rectangular removal. No arbitrary choice of a
relative periodic basis is required. -/
namespace SFTDimension.Signed.Countdown.Pad
open RelationTail RelationStrip Countdown
open Bipartite Periodic PeriodicAction OrbitCount PrefixBasis ProtectedFactors PeriodBound

variable {d H a : Nat}

def inc (d a : Nat) : Mat d (d+a) where
  act x := join x (fun _=>0)
  add x y i := by cases i using Fin.addCases <;> simp only [join_left,join_right] <;> rfl
  pos x h i := by cases i using Fin.addCases <;> simp only [join_left,join_right]; exact h _; exact Int.le_refl _

def ret (A : ZMat d d) (a : Nat) : ZMat (d+a) d where
  act x := A (first x)
  add _ _ _ := A.add _ _ _

theorem inc_entry (u : Fin d) (v : Fin (d+a)) :
    mult (inc d a) u v=if v=left u then 1 else 0 := by
  apply Int.ofNat_inj.mp
  rw [mult_cast]
  change join (unitVec u) (fun _=>0) v=_
  cases v using Fin.addCases with
  | left v =>
    rw [join_left]
    have e : left (a:=a) v=left u ↔ u=v := by
      constructor
      · intro e; exact Fin.ext ((congrArg Fin.val e).symm)
      · intro e; subst v; rfl
    simp [unitVec,e]
    split <;> rfl
  | right v =>
    have e : right (d:=d) v≠left (a:=a) u := by
      intro e; have h:=congrArg (fun x : Fin (d+a)=>x.val) e; simp at h; omega
    rw [join_right]
    simp [e]

@[simp] theorem ret_left (A : ZMat d d) (u v : Fin d) :
    (ret A a).entry (left u) v=A.entry u v := by
  change A (first (unitVec (left (a:=a) u))) v=_
  rw [first_unit_left]; rfl

@[simp] theorem ret_right (A : ZMat d d) (u : Fin a) (v : Fin d) :
    (ret A a).entry (right u) v=0 := by
  change A (first (unitVec (right (d:=d) u))) v=0
  rw [first_unit_right,ZMat.zero]

theorem source (A : ZMat d d) : (integral (inc d a)).mul (ret A a)=A := by
  apply ZMat.ext; funext x
  change A (first (join x (fun _ : Fin a=>0)))=A x
  rw [first_join]

theorem target (A : ZMat d d) : (ret A a).mul (integral (inc d a))=TailStrip.pad A a := by
  apply ZMat.ext; funext x
  change join (A (first x)) (fun _ : Fin a=>0)=
    join (A (first x)) (fun h=>TailStrip.zeroMat d a (first x) h+TailStrip.zeroMat a a (last x) h)
  rfl

def addPad (A : ZMat d d) (a : Nat) : Walk A (TailStrip.pad A a) (integral (inc d a)) 0 :=
  .edge _ _ (source A) (target A)

def removePad (A : ZMat d d) (a : Nat) : Walk (TailStrip.pad A a) A (ret A a) 1 :=
  .back _ _ (source A) (target A)

def trimDest {d e : Nat} (V : Mat d e) (g : Fin e→Nat) (n : Nat) : Mat d e :=
  Signed.matrix fun u v=>if g v<n then mult V u v else 0

theorem trim_embed {d e : Nat} (V : Mat d e) (g : Fin e→Nat) (n : Nat) :
    ∃ E : Embed (trimDest V g n) V,E.keep=fun a=>decide (g a.dst<n) := by
  apply submatrix
  intro u v
  rw [trimDest,Signed.mult_matrix]
  by_cases q:g v<n
  · rw [if_pos q,List.filter_eq_self.mpr]
    · simp [arrows]
    · intro a ha; simp [arrows] at ha; obtain ⟨_,rfl⟩:=ha; simp [q]
  · rw [if_neg q]
    have h : (List.filter (fun a : Arrow V=>decide (g a.dst<n)) (arrows V u v))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha; simp [arrows] at ha; obtain ⟨_,rfl⟩:=ha; simp [q]
    rw [h]; rfl

theorem pad_cost_trim (pos : 0<H) (M : Table d) (a : Nat) (n : Nat) (hn : 0<n) :
    cost (integral (inc (d*H) a)) (ret (clock pos M) a) n=
      posCost (inc (d*H) a) (trimDest (reduce n (ret (clock pos M) a)) (level pos) n) n := by
  let U:=inc (d*H) a
  let V:=reduce n (ret (clock pos M) a)
  have gr : CoGraded (U.thenM V) (level pos) := by
    intro w
    let t := unpack (R:=U) (S:=V) rfl w
    have hu := (fields (R:=U) (S:=V) rfl w).1
    have hv := (fields (R:=U) (S:=V) rfl w).2
    change t.left.src=w.src at hu
    change t.right.dst=w.dst at hv
    have e : t.left.dst=left t.left.src := by
      have p : 0<mult U t.left.src t.left.dst := Nat.zero_lt_of_lt t.left.copy.isLt
      rw [inc_entry] at p
      split at p <;> simp_all
    have nz : (ret (clock pos M) a).entry t.right.src t.right.dst ≠ 0 := by
      intro z; have nz:=t.right.copy.isLt
      simp [V,reduce,z] at nz
    have hs : t.right.src=left t.left.src := t.ok.symm.trans e
    rw [hs,ret_left,clock_entry] at nz
    rw [←hu,←hv]
    by_cases q : level pos t.left.src=0
    · exact Or.inl q
    · rw [if_neg q] at nz
      split at nz
      · rename_i h; exact Or.inr h.2.symm
      · contradiction
  obtain ⟨E,hE⟩ := trim_embed V (level pos) n
  obtain ⟨D,hD⟩ : ∃ D : Embed U U,D.keep=fun _=>true := by
    apply submatrix
    intro u v; rw [List.filter_eq_self.mpr (fun _ _=>rfl)]; simp [arrows]
  have active (m : Nat) (hm : 0<m) (le : m≤n) (i : Fin (count (U.thenM V) m)) :
      (D.prod E).active m (representative (U.thenM V) m i)=true := by
    let x := representative (U.thenM V) m i
    have hx : Least x m := OrbitCount.least i
    apply ((D.prod E).active_iff hx).mpr
    intro k
    let t := unpack (R:=U) (S:=V) rfl (x.word k)
    change (D.keep t.left && E.keep t.right)=true
    rw [hD,hE,Bool.true_and,decide_eq_true_eq]
    have he := (fields (R:=U) (S:=V) rfl (x.word k)).2
    change t.right.dst=(x.word k).dst at he
    rw [he,x.next k]
    have small := co_periodic_bounded (level pos) gr x hx (k+1)
    unfold levelAt at small; omega
  rw [cost_lift (show Cong n (integral U) (integral U) from fun _ _=>rfl) (reduce_spec n _) hn (Nat.le_refl n),
    ←kept_cost_through D E active hn]

theorem same_pad_cost (pos : 0<H) (M M' : Table d) (a n : Nat) (hn : 0<n)
    (low : ∀ i j h,h<n→M i j h=M' i j h) :
    cost (integral (inc (d*H) a)) (ret (clock pos M) a) n=
      cost (integral (inc (d*H) a)) (ret (clock pos M') a) n := by
  rw [pad_cost_trim pos M a n hn,pad_cost_trim pos M' a n hn]
  congr 1
  apply mat_ext; intro u v; rw [trimDest,mult_matrix,trimDest,mult_matrix]
  by_cases q:level pos v<n
  · rw [if_pos q,if_pos q]
    have eq : (ret (clock pos M) a).entry u v=(ret (clock pos M') a).entry u v := by
      cases u using Fin.addCases with
      | left u =>
        rw [ret_left,ret_left,clock_entry,clock_entry]
        split
        · exact low _ _ _ q
        · rfl
      | right u => simp
    rw [reduce,mult_matrix,reduce,mult_matrix,eq]
  · rw [if_neg q,if_neg q]

open RightRoot in
theorem right_update_low (M : Table d) (i j : Fin d) (a n : Nat) (late : n<a) :
    ∀ u v h,h<n→M u v h=update M i j a u v h := by
  intro u v h lt
  simp [update,show ¬a≤h by omega,show h+1≠a by omega]

/-- Every delayed right root connects the actual unpadded endpoints.
The extra inverse tick of rectangular removal is accounted for. -/
theorem right_root_unpadded (pos : 0<H) (fit : a≤H) (ha : 0<a)
    {M : Table d} (bounded : WindowBound M H a) {i j : Fin d} (ne : i≠j) :
    ∃ (P : ZMat (d*H) (d*H))
      (w : Walk (clock pos M) (clock pos (RightRoot.update M i j a)) P (a+1)),
      (∀ x,(clock pos (RightRoot.update M i j a)).iter a (P x)=
        (clock pos (RightRoot.update M i j a)).iter (a+(a+1)) x) ∧
      ∀ n : Nat,0<n → n<a→w.value n=0 := by
  let A:=clock pos M
  let M' := RightRoot.update M i j a
  let B:=clock pos M'
  obtain ⟨P,w,hp,hc⟩ := right_root_stripped pos fit ha bounded ne
  let whole := castLag (show 0+a+1=a+1 by omega) (((addPad A a).comp w).comp (removePad B a))
  refine ⟨_,whole,?_,?_⟩
  · intro x
    change B.iter a (B (first (P (join x (fun _ : Fin a=>0)))))=B.iter (a+(a+1)) x
    have e := congrArg first (hp (join x (fun _ : Fin a=>0)))
    change first ((TailStrip.pad B a).iter a (P (join x (fun _ : Fin a=>0))))=
      first ((TailStrip.pad B a).iter (a+a) (join x (fun _ : Fin a=>0))) at e
    rw [pad_first_iter,pad_first_iter,first_join] at e
    rw [B.turn,show a+(a+1)=(a+a)+1 by omega]
    exact congrArg B.act e
  · intro n hn le
    have eq := same_pad_cost pos M M' a n hn (right_update_low M i j a n le)
    have bd:=cost_bound (integral (inc (d*H) a)) (ret A a) hn
    unfold whole castLag
    rw [TailStrip.value_cast]
    change ((cost (integral (inc (d*H) a)) (ret A a) n+w.value n)%n+
      (n-cost (integral (inc (d*H) a)) (ret B a) n)%n)%n=0
    rw [hc n hn le] -- simplify zero and opposite residues
    simp only [Nat.add_zero,Nat.mod_eq_of_lt bd]
    rw [←eq]
    let c:=cost (integral (inc (d*H) a)) (ret A a) n
    change (c+(n-c)%n)%n=0
    change c<n at bd
    by_cases h:c=0
    · simp [h]
    · rw [Nat.mod_eq_of_lt (by omega : n-c<n),show c+(n-c)=n by omega,Nat.mod_self]

#print axioms same_pad_cost
#print axioms right_root_unpadded
end SFTDimension.Signed.Countdown.Pad
