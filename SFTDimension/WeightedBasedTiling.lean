import SFTDimension.WeightedWalkCount
import SFTDimension.CommonHubMenu

/-! All *based* closed weighted walks, not only first returns, in
bijection with unit-time periodic tilings having a hub cut at zero.
This includes walks containing intermediate visits and parallel
arrow names. -/
namespace SFTDimension.WeightedBasedTiling
open Rectangle Retiming ReturnPathMass WeightedWalkCount ReturnRenewal
variable {d n : Nat} {A : Counts d} {o : Fin d}

def cut : List (Letter A) → Int → Letter A → Prop
  | [],_,_ => False
  | a::w,i,x => (i=0 ∧ x=a) ∨ cut w (i-a.edge.len) x

theorem len_cons (a : Letter A) (w : List (Letter A)) :
    (length (a::w):Int)=a.edge.len+length w := by
  unfold length Edge.len
  simp [Int.natCast_add]

theorem cut_bound {w : List (Letter A)} {i : Int} {x : Letter A}
    (h : cut w i x) : 0≤i ∧ i+x.edge.len≤length w := by
  induction w generalizing i x with
  | nil => exact False.elim h
  | cons a w ih =>
    rw [cut] at h; rw [len_cons]
    rcases h with ⟨rfl,rfl⟩|h
    · omega
    · have h' := ih h
      have := a.edge.pos
      omega

theorem cut_cover {w : List (Letter A)} {t : Int} (lo : 0≤t) (hi : t<length w) :
    ∃ i x, cut w i x ∧ i≤t ∧ t<i+x.edge.len := by
  induction w generalizing t with
  | nil => simp [length] at hi; omega
  | cons a w ih =>
    rw [len_cons] at hi
    by_cases q : t<a.edge.len
    · exact ⟨0,a,.inl ⟨rfl,rfl⟩,lo,by omega⟩
    · obtain ⟨i,x,h,l,u⟩ := ih (t:=t-a.edge.len) (by omega) (by omega)
      exact ⟨i+a.edge.len,x,.inr (by rwa [show i+a.edge.len-a.edge.len=i by omega]),by omega,by omega⟩

theorem cut_sep {w : List (Letter A)} {i j : Int} {x y : Letter A}
    (h : cut w i x) (g : cut w j y) :
    (i=j ∧ x=y) ∨ i+x.edge.len≤j ∨ j+y.edge.len≤i := by
  induction w generalizing i j x y with
  | nil => exact False.elim h
  | cons a w ih =>
    rw [cut] at h g
    rcases h with ⟨rfl,rfl⟩|h <;> rcases g with ⟨rfl,rfl⟩|g
    · exact .inl ⟨rfl,rfl⟩
    · have := (cut_bound g).1; exact .inr (.inl (by omega))
    · have := (cut_bound h).1; exact .inr (.inr (by omega))
    · rcases ih h g with ⟨eq,e⟩|p|q
      · exact .inl ⟨by omega,e⟩
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))

theorem cut_start {w : List (Letter A)} {u v : Fin d} (W : Walk u v w)
    {x : Letter A} (h : cut w 0 x) : x.edge.src=u := by
  cases w with
  | nil => exact False.elim h
  | cons a w =>
    rcases h with ⟨_,rfl⟩|h
    · exact W.1
    · have := (cut_bound h).1
      have := a.edge.pos
      omega

theorem cut_end {w : List (Letter A)} {u v : Fin d} (W : Walk u v w)
    {i : Int} {x : Letter A} (h : cut w i x) (e : i+x.edge.len=length w) : x.edge.dst=v := by
  induction w generalizing i x u with
  | nil => exact False.elim h
  | cons a w ih =>
    rw [len_cons] at e
    rcases h with ⟨rfl,rfl⟩|h
    · have z : length w=0 := by omega
      cases w with
      | nil => exact W.2
      | cons b w => have : length (b::w)=b.edge.extra+1+length w := rfl; omega
    · exact ih W.2 h (by omega)

theorem cut_join {w : List (Letter A)} {u v : Fin d} (W : Walk u v w)
    {i j : Int} {x y : Letter A} (h : cut w i x) (g : cut w j y)
    (e : i+x.edge.len=j) : x.edge.dst=y.edge.src := by
  induction w generalizing i j x y u with
  | nil => exact False.elim h
  | cons a w ih =>
    rcases h with ⟨rfl,rfl⟩|h <;> rcases g with ⟨rfl,rfl⟩|g
    · have := y.edge.pos; omega
    · have k : j-x.edge.len=0 := by omega
      rw [k] at g
      exact (cut_start W.2 g).symm
    · have := (cut_bound h).1
      have := y.edge.pos
      have := x.edge.pos
      omega
    · exact ih W.2 h g (by omega)

theorem cut_first (a : Letter A) (w : List (Letter A)) : cut (a::w) 0 a := .inl ⟨rfl,rfl⟩

theorem cut_eq_inj {w z : List (Letter A)} (h : ∀ i x,cut w i x↔cut z i x) : w=z := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => rfl
    | cons a z => exact False.elim ((h 0 a).mpr (cut_first a z))
  | cons a w ih =>
    cases z with
    | nil => exact False.elim ((h 0 a).mp (cut_first a w))
    | cons b z =>
      have q := (h 0 a).mp (cut_first a w)
      have ab : a=b := by
        rcases q with ⟨_,e⟩|e
        · exact e
        · have := (cut_bound e).1; have := b.edge.pos; omega
      subst b
      congr 1
      apply ih
      intro i x
      constructor
      · intro p
        have j := (cut_bound p).1
        have q := (h (i+a.edge.len) x).mp (.inr (by rwa [show i+a.edge.len-a.edge.len=i by omega]))
        rcases q with ⟨e,_⟩|q
        · have := a.edge.pos; omega
        · rwa [show i+a.edge.len-a.edge.len=i by omega] at q
      · intro p
        have j := (cut_bound p).1
        have q := (h (i+a.edge.len) x).mpr (.inr (by rwa [show i+a.edge.len-a.edge.len=i by omega]))
        rcases q with ⟨e,_⟩|q
        · have := a.edge.pos; omega
        · rwa [show i+a.edge.len-a.edge.len=i by omega] at q

theorem shifted_mod (i a q : Int) : (i+a)%q=(i%q+a)%q := by
  rw [Int.add_emod i a q,Int.add_emod (i%q) a q,Int.emod_emod]

/-- Repeat the complete finite walk on the original integer clock. -/
def repeatCuts (n : Nat) (w : List (Letter A)) : Starts (Letter A) :=
  fun i x=>cut w (i%(n:Int)) x

theorem repeat_tiled {w : List (Letter A)} (W : Walk o o w)
    (len : length w=n) (pos : 0<n) : Tiled (lab A) (repeatCuts n w) := by
  have np : 0<(n:Int) := by omega
  have nn : (n:Int)≠0 := by omega
  have lo (i : Int) := Int.emod_nonneg i nn
  have hi (i : Int) := Int.emod_lt_of_pos i np
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨i,x,h,l,u⟩ := cut_cover (w:=w) (lo t) (by rw [len]; exact hi t)
    have z := cut_bound h
    let j := t+(i-t%(n:Int))
    have mod : j%(n:Int)=i := by
      unfold j; rw [shifted_mod,show t%(n:Int)+(i-t%(n:Int))=i by omega,Int.emod_eq_of_lt z.1 (by have := x.edge.pos; omega)]
    exact ⟨j,x,by unfold repeatCuts; rwa [mod],by unfold j; omega,by change t<j+x.edge.len; unfold j; omega⟩
  · intro i x j y h g
    change cut w (i%(n:Int)) x at h
    change cut w (j%(n:Int)) y at g
    have B := cut_bound h
    have C := cut_bound g
    have bx := x.edge.pos
    have byy := y.edge.pos
    change (i=j ∧ x=y) ∨ i+x.edge.len≤j ∨ j+y.edge.len≤i
    by_cases q : i+x.edge.len≤j
    · exact .inr (.inl q)
    by_cases p : j+y.edge.len≤i
    · exact .inr (.inr p)
    by_cases e : i≤j
    · have R : j%(n:Int)=i%(n:Int)+(j-i) := by
        rw [show j=i+(j-i) by omega,shifted_mod,Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
      rw [R] at g
      rcases cut_sep h g with ⟨eq,xy⟩|r|r
      · exact .inl ⟨by omega,xy⟩
      · omega
      · omega
    · have R : i%(n:Int)=j%(n:Int)+(i-j) := by
        rw [show i=j+(i-j) by omega,shifted_mod,Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
      rw [R] at h
      rcases cut_sep g h with ⟨eq,xy⟩|r|r
      · exact .inl ⟨by omega,xy.symm⟩
      · omega
      · omega
  · intro i x j y h g e
    change cut w (i%(n:Int)) x at h
    change cut w (j%(n:Int)) y at g
    change i+x.edge.len=j at e
    change x.edge.dst=y.edge.src
    have z := cut_bound h
    have q : j%(n:Int)=(i%(n:Int)+x.edge.len)%(n:Int) := by rw [←e,shifted_mod]
    by_cases last : i%(n:Int)+x.edge.len=(n:Int)
    · rw [last,Int.emod_self] at q
      rw [q] at g
      exact (cut_end W h (by omega)).trans (cut_start W g).symm
    · rw [Int.emod_eq_of_lt (a:=i%(n:Int)+x.edge.len) (b:=(n:Int)) (by have := x.edge.pos; omega) (by omega)] at q
      exact cut_join W h g q.symm

def BasedFixed (A : Counts d) (o : Fin d) (n : Nat) :=
  {X : Words A // Tiled (lab A) X ∧ shift X n=X ∧ HubVisits.Visit (lab A) X o 0}

def basedTiling (pos : 0<n) (p : Paths A o o n) : BasedFixed A o n := by
  refine ⟨repeatCuts n p.val,repeat_tiled p.property.1 p.property.2 pos,?_,?_⟩
  · funext i x; unfold shift repeatCuts; rw [Int.add_emod_right]
  · have notnil : p.val≠[] := by
      intro q; have z := p.property.2; rw [q] at z; simp [length] at z; omega
    obtain ⟨a,w,eq⟩ := List.exists_cons_of_ne_nil notnil
    have src : a.edge.src=o := by
      have W := p.property.1
      rw [eq] at W
      exact W.1
    exact ⟨a,by unfold repeatCuts; rw [eq,Int.zero_emod]; exact cut_first a w,src⟩

theorem basedTiling_inj (pos : 0<n) :
    Function.Injective (basedTiling (A:=A) (o:=o) pos) := by
  intro p q eq
  apply Subtype.ext
  apply cut_eq_inj
  intro i x
  have E := congrArg Subtype.val eq
  change repeatCuts n p.val=repeatCuts n q.val at E
  have E := congrArg (fun X=>X i x) E
  change cut p.val (i%(n:Int)) x=cut q.val (i%(n:Int)) x at E
  by_cases lo : 0≤i
  · by_cases hi : i<(n:Int)
    · rw [Int.emod_eq_of_lt lo hi] at E
      rw [E]
    · constructor <;> intro t <;> have b := cut_bound t
      · have := x.edge.pos; have := p.property.2; omega
      · have := x.edge.pos; have := q.property.2; omega
  · constructor <;> intro t <;> have b := cut_bound t <;> omega

/-- Recover a finite named walk between any two specified starts in
a valid tiling. The final start is not included in the word. -/
theorem collect {X : Words A} (til : Tiled (lab A) X)
    (n : Nat) (t : Int) (a b : Letter A)
    (ha : X t a) (hb : X (t+n) b) :
    ∃ w, Walk a.edge.src b.edge.src w ∧ length w=n ∧
      ∀ i x,cut w i x→X (t+i) x := by
  induction n using Nat.strongRecOn generalizing t a b with
  | ind n ih =>
    cases n with
    | zero =>
      have q := til.sep ha (by simpa using hb : X t b)
      have ap := a.edge.pos
      have bp := b.edge.pos
      have eq : a=b := by
        rcases q with ⟨_,eq⟩|q|q
        · exact eq
        · change t+a.edge.len≤t at q; omega
        · change t+b.edge.len≤t at q; omega
      exact ⟨[],(show a.edge.src=b.edge.src from congrArg (fun x : Letter A=>x.edge.src) eq),rfl,fun _ _ h=>False.elim h⟩
    | succ n =>
      have ap := a.edge.pos
      have bp := b.edge.pos
      have le : a.edge.len≤(n+1:Nat) := by
        rcases til.sep ha hb with ⟨e,_⟩|q|q
        · omega
        · change t+a.edge.len≤t+(n+1:Nat) at q; omega
        · change t+(n+1:Nat)+b.edge.len≤t at q; omega
      let k := a.edge.extra+1
      have eq : (k:Int)=a.edge.len := by unfold k Edge.len; omega
      have kl : k≤n+1 := by omega
      have kp : 0<k := by omega
      obtain ⟨y,hy,he⟩ := til.next ha
      change X (t+a.edge.len) y at hy
      change a.edge.dst=y.edge.src at he
      have e : t+a.edge.len+((n+1-k:Nat):Int)=t+(n+1:Nat) := by omega
      obtain ⟨w,W,len,h⟩ := ih (n+1-k) (by omega) (t+a.edge.len) y b hy (by rwa [e])
      refine ⟨a::w,⟨rfl,he.symm ▸ W⟩,?_,?_⟩
      · change k+length w=n+1
        rw [len]; omega
      · intro i x p
        rcases p with ⟨rfl,rfl⟩|p
        · simpa using ha
        · have e := h (i-a.edge.len) x p
          rwa [show t+a.edge.len+(i-a.edge.len)=t+i by omega] at e

/-- A fixed point of the length-n shift repeats its start predicates
for every integer translate by n, including negative translates. -/
theorem periodic_at_residue {X : Words A} (per : shift X n=X) (i : Int) (x : Letter A) :
    X i x ↔ X (i%(n:Int)) x := by
  have p (j : Int) : X (j+n) x ↔ X j x := by
    change shift X n j x ↔ X j x; rw [per]
  have pos (j : Int) (k : Nat) : X (j+(k:Int)*(n:Int)) x ↔ X j x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,p,ih]
  have neg (j : Int) (k : Nat) : X (j-(k:Int)*(n:Int)) x ↔ X j x := by
    have e := pos (j-(k:Int)*(n:Int)) k
    rw [show j-(k:Int)*(n:Int)+(k:Int)*(n:Int)=j by omega] at e
    exact e.symm
  have every (j k : Int) : X (j+k*(n:Int)) x ↔ X j x := by
    cases k with
    | ofNat k => exact pos j k
    | negSucc k =>
      have e := neg j (k+1)
      simpa only [Int.negSucc_eq,Int.natCast_succ,Int.neg_mul,Int.sub_eq_add_neg] using e
  have q := every (i%(n:Int)) (i/(n:Int))
  rw [Int.mul_comm (i/(n:Int)) (n:Int),Int.emod_add_mul_ediv] at q
  exact q

theorem basedTiling_surj (pos : 0<n) :
    Function.Surjective (basedTiling (A:=A) (o:=o) pos) := by
  intro X
  obtain ⟨a,ha,hs⟩ := X.property.2.2
  have h : X.val (0+(n:Int)) a := by
    change shift X.val n 0 a; rw [X.property.2.1]; exact ha
  obtain ⟨w,W,len,sub⟩ := collect X.property.1 n 0 a a ha h
  let p : Paths A o o n := ⟨w,hs ▸ W,len⟩
  refine ⟨p,Subtype.ext ?_⟩
  change repeatCuts n w=X.val
  apply Eq.symm; apply Tiled.maximal (repeat_tiled (hs ▸ W) len pos) X.property.1
  intro i x h
  apply (periodic_at_residue X.property.2.1 i x).mpr
  exact (by have q := sub (i%(n:Int)) x h; simpa using q)

section Transport
variable {e : Nat} {B : Counts e} {p : Fin e}
variable (f : RankTiling.Iso (lab A) (lab B)) (keep : RankTiling.Keeps o p f)

def fixedMap (X : BasedFixed A o n) : BasedFixed B p n :=
  ⟨f.act X.val,f.good X.property.1,
    by rw [←shift_code f.forward,X.property.2.1],
    (keep _ X.property.1 0).mpr X.property.2.2⟩

theorem fixedMap_inj : Function.Injective (fixedMap f keep (n:=n)) := by
  intro X Y eq
  apply Subtype.ext
  have he := congrArg (fun z : BasedFixed B p n=>f.inv z.val) eq
  change f.inv (f.act X.val)=f.inv (f.act Y.val) at he
  rwa [f.left X.property.1,f.left Y.property.1] at he

theorem fixedMap_surj : Function.Surjective (fixedMap f keep (n:=n)) := by
  intro Y
  let X := fixedMap f.flip (IsolatedInventory.RankTiling_inv_keeps keep) Y
  exact ⟨X,Subtype.ext (f.right Y.property.1)⟩

include f keep in
/-- All based weighted-walk cardinalities survive a hub-keeping
weighted recoding, with no cutoff or bounded hub return assumption. -/
theorem based_counts_transport (a : Good A) (b : Good B) :
    ∀ n, ∃ t, Card (Paths A o o n) t ∧ Card (Paths B p p n) t := by
  intro n
  have ac := count_card a o o n
  have bc := count_card b p p n
  cases n with
  | zero =>
    have eq : count A o o 0=count B p p 0 := by simp [count]
    exact ⟨count A o o 0,ac,eq.symm ▸ bc⟩
  | succ n =>
    have pos : 0<n+1 := by omega
    have ax := Card.transport ac (basedTiling pos) (basedTiling_inj pos) (basedTiling_surj pos)
    have bx := Card.transport bc (basedTiling pos) (basedTiling_inj pos) (basedTiling_surj pos)
    have ab := Card.transport ax (fixedMap f keep) (fixedMap_inj f keep) (fixedMap_surj f keep)
    have eq := Card.unique ab bx
    exact ⟨_,ac,eq.symm ▸ bc⟩

include f keep in
theorem hub_resolvent_invariant (a : Good A) (b : Good B) :
    HubCofactor.resolvent (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency A)) o o =
    HubCofactor.resolvent (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency B)) p p :=
  equal_based_resolvent a b o p (based_counts_transport f keep a b)

include f keep in
/-- A fixed determinant polynomial together with exact hub retention
gives the *same* diagonal cofactor polynomial, even across rank
changes. No norm or extraction-depth estimates are needed. -/
theorem hub_cofactor_invariant (a : Good A) (b : Good B)
    (det_eq : SeriesDeterminant.det (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency A)) =
      SeriesDeterminant.det (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency B))) :
    SeriesAdjugate.adjugate (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency A)) o o =
    SeriesAdjugate.adjugate (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency B)) p p :=
  equal_based_cofactor a b o p (based_counts_transport f keep a b) det_eq

end Transport

#print axioms based_counts_transport
#print axioms hub_cofactor_invariant
#print axioms collect
#print axioms basedTiling_surj
#print axioms repeat_tiled
#print axioms basedTiling_inj
#print axioms cut_cover
#print axioms cut_join
#print axioms cut_eq_inj
end SFTDimension.WeightedBasedTiling
