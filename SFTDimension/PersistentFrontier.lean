import SFTDimension.RichHubPadding

/-! Persistent connector reserve. The left edge E of the tagged
window is fixed before its length t is known. A deleted transfer
reservoir replenishes itself and M connectors at every iteration. -/
namespace SFTDimension.HubPaddingSupply.Frontier
open Rectangle IsolateShort RankTiling
variable {d : Nat} {A : Counts d} {o : Fin d}

theorem transfer_add (x y : Fin d→Nat) (v : Fin d) :
    transfer A o (fun j=>x j+y j) v = transfer A o x v + transfer A o y v := by
  unfold transfer
  split
  next => rfl
  next =>
    have aux (l : List (Fin d)) :
        (l.map (fun u=>(x u+y u)*(A ⟨u,v,0⟩).toNat)).sum =
        (l.map (fun u=>x u*(A ⟨u,v,0⟩).toNat)).sum +
        (l.map (fun u=>y u*(A ⟨u,v,0⟩).toNat)).sum := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        rw [Nat.add_mul]
        omega
    exact aux _

def stock (A : Counts d) (o : Fin d) (x : Fin d→Nat) : Nat → Fin d→Nat
  | 0 => fun _=>0
  | n+1 => fun j=>stock A o x n j+evolve A o x n j

theorem stock_zero {x : Fin d→Nat} (hz : x o=0) (n : Nat) : stock A o x n o=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [stock,ih,evolve_zero hz n]

theorem transfer_stock (x : Fin d→Nat) (n : Nat) (v : Fin d) :
    transfer A o (stock A o x n) v + x v =
      stock A o x n v + evolve A o x n v := by
  induction n with
  | zero =>
    have z : transfer A o (fun _=>0) v=0 := by
      unfold transfer; split
      · rfl
      · have aux (l : List (Fin d)) : (l.map (fun _=>0)).sum=0 := by
          induction l <;> simp_all
        simpa using aux (List.finRange d)
    simp [stock,evolve,z]
  | succ n ih =>
    change transfer A o (fun j=>stock A o x n j+evolve A o x n j) v + x v =
      (stock A o x n v+evolve A o x n v) + transfer A o (evolve A o x n) v
    rw [transfer_add]
    omega

theorem vector_bound (x : Fin d→Nat) : ∀j,x j≤((List.finRange d).map x).sum := by
  intro j
  have aux (L : List (Fin d)) (h : j∈L) : x j≤(L.map x).sum := by
    induction L with
    | nil => simp at h
    | cons v L ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with e|e
      · subst v; omega
      · have := ih e; omega
  exact aux _ (List.mem_finRange _)

/-- Finite stock with M net new connectors per vertex per step. -/
theorem persistent_stock {x : Fin d→Nat} (hz : x o=0) (grow : Abundant A o x) (M : Nat) :
    ∃ z : Fin d→Nat, z o=0 ∧ ∀v,v≠o→z v+M≤transfer A o z v := by
  obtain ⟨L,hL⟩ := grow (((List.finRange d).map x).sum+M)
  refine ⟨stock A o x L,stock_zero hz L,?_⟩
  intro j ne
  have hi := hL L (Nat.le_refl _) j ne
  have lo := vector_bound x j
  have eq := transfer_stock (A:=A) (o:=o) x L j
  omega

/-- At every step release M connectors and expand the same fixed
stock; the latter is replenished with surplus. -/
theorem persistent_window {z : Fin d→Nat} {k M : Nat}
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (hz : z o=0) (gain : ∀v,v≠o→z v+M≤transfer A o z v)
    (enough : ∀v,v≠o→((z v+M:Nat):Int)≤A ⟨o,v,k⟩) (t : Nat) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d,j.src≠o→B j=A j) ∧ (∀ j : Edge d,j.extra<k→B j=A j) ∧
      (∀ j : Edge d,j.src=o→j.dst=o→A j≤B j) ∧
      (∀ v,v≠o→∀i≤t,(M:Int)≤B ⟨o,v,k+i⟩) := by
  induction t generalizing A k with
  | zero =>
    refine ⟨A,.id o a (RestrictedDrain.finite_bounded f),f,
      fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>Int.le_refl _,?_⟩
    intro v ne i le
    have eq : i=0 := by omega
    subst i
    have p:=enough v ne
    simpa only [Nat.add_zero] using (show (M:Int)≤A ⟨o,v,k⟩ by omega)
  | succ t ih =>
    let B:=advanceTable A o k z
    have cap (v : Fin d) : (z v:Int)≤A ⟨o,v,k⟩ := by
      by_cases q:v=o
      · subst v; rw [hz]; exact a _
      · have w:=enough v q; omega
    have p:=advance_passage a f hz cap
    have ex : Expands A B :=
      schedule a p.good (choice o k z) (choice_rect o k z hz) (fun _ _ _ _=>rfl) (fun _=>rfl)
    have bf:=finite_chain f ex
    have fix : ∀j : Edge d,j.src≠o→B j=A j := fun j ne=>advance_fixed j ne
    have gB : ∀v,v≠o→z v+M≤transfer B o z v := by
      rw [transfer_fixed fix hz]; exact gain
    have next (v : Fin d) (ne : v≠o) : ((z v+M:Nat):Int)≤B ⟨o,v,k+1⟩ :=
      Int.le_trans (Int.ofNat_le.mpr (gain v ne)) (advance_frontier a v ne)
    obtain ⟨C,q,cf,cfix,low,loops,win⟩:=ih p.good bf gB next
    refine ⟨C,p.trans q,cf,fun j ne=>(cfix j ne).trans (fix j ne),
      fun j lt=>(low j (by omega)).trans (advance_low j lt),
      fun j s t' =>Int.le_trans (advance_loop a hz j s t') (loops j s t'),?_⟩
    intro v ne i ti
    cases i with
    | zero =>
      rw [Nat.add_zero,low _ (by simp),advance_here]
      have h:=enough v ne
      omega
    | succ i =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using win v ne i (by omega)

/-- Choose a persistent stock before E. The resulting E-window is
available for *all* finite lengths t, each as an actual finite table. -/
theorem abundant_persistent_window {x : Fin d→Nat} {k : Nat}
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (hz : x o=0) (seed : ∀v,(x v:Int)≤A ⟨o,v,k⟩)
    (grow : Abundant A o x) (M : Nat) :
    ∃ L, ∀ E≥L, ∀ t : Nat,
      ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d,j.src≠o→B j=A j) ∧
      (∀ j : Edge d,j.src=o→j.dst=o→A j≤B j) ∧
      (∀ v,v≠o→∀i≤t,(M:Int)≤B ⟨o,v,E+i⟩) := by
  obtain ⟨z,zh,gain⟩ := persistent_stock hz grow M
  obtain ⟨L,hL⟩ := grow (((List.finRange d).map z).sum+M)
  refine ⟨L+k,fun E e t=>?_⟩
  obtain ⟨B,p,b,bfix,_,loops,frontier⟩ := advance_many a f hz seed (E-k)
  have zB : ∀v,v≠o→z v+M≤transfer B o z v := by
    rw [transfer_fixed bfix zh]
    exact gain
  have eq : k+(E-k)=E := by omega
  have cap (j : Fin d) (ne : j≠o) : ((z j+M:Nat):Int)≤B ⟨o,j,E⟩ := by
    rw [←eq]
    exact Int.le_trans (Int.ofNat_le.mpr (Nat.le_trans
      (Nat.add_le_add_right (vector_bound z j) M) (hL _ (by omega) j ne))) (frontier j)
  obtain ⟨C,q,cf,cfix,_,cloops,win⟩ := persistent_window p.good b zh zB cap t
  exact ⟨C,p.trans q,cf,fun j ne=>(cfix j ne).trans (bfix j ne),
    fun j s t=>Int.le_trans (loops j s t) (cloops j s t),win⟩

/-- The threshold is based solely on the original deleted unit matrix
and the supplied seed. Any later table with that deletion and seed
may use it. This makes the two independent entrance/exit passes
simultaneously available. -/
theorem persistent_threshold {x : Fin d→Nat} {k : Nat}
    (hz : x o=0) (grow : Abundant A o x) (M : Nat) :
    ∃ L, ∀ {B : Counts d}, Good B → IsolateShort.FiniteTable B →
      (∀ j : Edge d,j.src≠o→j.dst≠o→B j=A j) →
      (∀v,(x v:Int)≤B ⟨o,v,k⟩) →
      ∀ E≥L, ∀ t : Nat,
      ∃ C, Retiming.Passage o B C ∧ IsolateShort.FiniteTable C ∧
        (∀ j : Edge d,j.src≠o→C j=B j) ∧
        (∀ j : Edge d,j.src=o→j.dst=o→B j≤C j) ∧
        (∀ v,v≠o→∀i≤t,(M:Int)≤C ⟨o,v,E+i⟩) := by
  obtain ⟨z,zh,gain⟩ := persistent_stock hz grow M
  obtain ⟨L,hL⟩ := grow (((List.finRange d).map z).sum+M)
  refine ⟨L+k,fun {B} bg bf fix seed E e t=>?_⟩
  obtain ⟨U,p,b,bfix,_,loops,frontier⟩ := advance_many bg bf hz seed (E-k)
  have zU : ∀v,v≠o→z v+M≤transfer U o z v := by
    rw [transfer_fixed bfix zh,transfer_internal_fixed fix zh]
    exact gain
  have eq : k+(E-k)=E := by omega
  have poweq := evolve_internal_fixed fix hz (E-k)
  have cap (j : Fin d) (ne : j≠o) : ((z j+M:Nat):Int)≤U ⟨o,j,E⟩ := by
    rw [←eq]
    have w := frontier j
    rw [poweq] at w
    exact Int.le_trans (Int.ofNat_le.mpr (Nat.le_trans
      (Nat.add_le_add_right (vector_bound z j) M) (hL _ (by omega) j ne))) w
  obtain ⟨C,q,cf,cfix,_,cloops,win⟩ := persistent_window p.good b zh zU cap t
  exact ⟨C,p.trans q,cf,fun j ne=>(cfix j ne).trans (bfix j ne),
    fun j s t=>Int.le_trans (loops j s t) (cloops j s t),win⟩

theorem both_persistent_windows {x y : Fin d → Nat} {k l : Nat}
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (hz : x o=0) (hy : y o=0)
    (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩)
    (oseed : ∀ v, (y v:Int)≤A ⟨v,o,l⟩)
    (grow : Abundant A o x) (ogrow : Abundant (transpose A) o y)
    (M : Nat) :
    ∃ L, ∀ E≥L, ∀ t : Nat, ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B j=A j) ∧
      (∀ j : Edge d, j.src=o → j.dst=o → A j≤B j) ∧
      (∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨o,v,E+i⟩) ∧
      (∀ v, v≠o → ∀ i≤t, (M:Int)≤B ⟨v,o,E+i⟩) := by
  obtain ⟨L,hL⟩ := abundant_persistent_window a f hz seed grow M
  obtain ⟨R,hR⟩ := persistent_threshold hy (k:=l) ogrow M
  refine ⟨L+R,fun E hE t => ?_⟩
  obtain ⟨C,p,c,fix,loops,entries⟩ := hL E (by omega) t
  -- In the transposed graph the source inequality required for `fix` is j.dst ≠ o.
  have intern' (j : Edge d) (s : j.src≠o) (t : j.dst≠o) :
      transpose C j=transpose A j := fix j.rev t
  have oseed' (v : Fin d) : (y v:Int)≤transpose C ⟨o,v,l⟩ := by
    by_cases ne : v=o
    · subst v; rw [hy]; exact p.good _
    · change (y v:Int)≤C ⟨v,o,l⟩
      rw [fix _ ne]
      exact oseed v
  obtain ⟨D,q,df,dfix,dloops,exits⟩ := hR (fun j => p.good j.rev)
    (RestrictedDrain.finite_transpose c) intern' oseed' E (by omega) t
  refine ⟨transpose D,p.trans (q.backwards (B:=transpose D) p.finite),
    RestrictedDrain.finite_transpose df,?_,?_,?_,?_⟩
  · intro j hs ht
    exact (dfix j.rev ht).trans (fix j hs)
  · intro j hs ht
    exact Int.le_trans (loops j hs ht) (dloops j.rev ht hs)
  · intro v ne i le
    change (M:Int)≤D ⟨v,o,E+i⟩
    rw [dfix _ ne]
    exact entries v ne i le
  · intro v ne i le
    exact exits v ne i le


#print axioms both_persistent_windows
#print axioms persistent_stock
#print axioms abundant_persistent_window
end SFTDimension.HubPaddingSupply.Frontier
