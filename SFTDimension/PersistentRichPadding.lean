import SFTDimension.PersistentFrontier
import SFTDimension.DistributedWeightedReserve

/-! Initial rank alignment with persistent windows. Per-tag payment
cost, rather than total payment list length, gives a uniform late
E independent of t, h and later extraction precision. -/
namespace SFTDimension.HubPaddingSupply.UniformPadding
open Rectangle IsolateShort RankTiling Frontier RankReserve
variable {d e : Nat} {A : Counts d} {o : Fin d}

theorem pay_repeat (u : Fin d) (K : List (Edge e)) (m : Nat) :
    payList (o:=o) u (repeatList m K)=repeatList m (payList (o:=o) u K) := by
  induction m with
  | zero=>rfl
  | succ m ih => rw [repeatList,repeatList,payList,List.map_append,←ih]; rfl

theorem single_tag_cost (h : d≤e) (o u : Fin d) (E t : Nat) (j : Edge d) :
    multiplicity (payList (o:=o) u (reqEntrances h o E t)) j≤(e:Int) := by
  let row (v : Fin e) := if d≤v.val then
      (List.range (t+1)).map (fun i=> (⟨Rectangle.inc h o,v,E+i⟩ : Edge e)) else []
  have rowcost (v : Fin e) :
      multiplicity (payList (o:=o) u (row v)) j≤1 := by
    unfold row payList
    split
    · rw [List.map_map]
      apply DistributedReserve.multiplicity_le_one
      change List.Pairwise (·≠·) _
      rw [List.pairwise_map]
      apply List.nodup_range.imp
      intro i k ne eq
      apply ne
      have q := congrArg Edge.extra eq
      change E+i=E+k at q
      omega
    · simp [multiplicity]
  have aux (L : List (Fin e)) :
      multiplicity (payList (o:=o) u (L.flatMap row)) j≤(L.length:Int) := by
    induction L with
    | nil=>simp [payList,multiplicity]
    | cons v L ih =>
      rw [List.flatMap_cons,payList,List.map_append,mult_append]
      have c := rowcost v
      change multiplicity (List.map (fun i : Edge e => ⟨o,u,i.extra⟩) (row v)) j≤1 at c
      change multiplicity (List.map (fun i : Edge e => ⟨o,u,i.extra⟩) (L.flatMap row)) j≤(L.length:Int) at ih
      simp only [List.length_cons,Int.natCast_succ]
      omega
  unfold reqEntrances
  simpa only [List.length_finRange] using aux (List.finRange e)

theorem repeat_tag_cost (h : d≤e) (o u : Fin d) (E t m : Nat) (j : Edge d) :
    multiplicity (payList (o:=o) u (repeatList m (reqEntrances h o E t))) j≤((m*e:Nat):Int) := by
  rw [pay_repeat,mult_repeat,Int.natCast_mul]
  exact Int.mul_le_mul_of_nonneg_left (single_tag_cost h o u E t j) (Int.natCast_nonneg m)

theorem realizes_persistent_rich {x y : Fin d → Nat} {k l : Nat} {u : Fin d}
    (h : d≤e) (m : Nat)
    (a : Good A) (f : IsolateShort.FiniteTable A) (ne : u≠o)
    (hz : x o=0) (hy : y o=0)
    (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩) (oseed : ∀ v, (y v:Int)≤A ⟨v,o,l⟩)
    (grow : Abundant A o x) (ogrow : Abundant (transpose A) o y) :
    ∃ L, ∀ E≥L, ∀ t : Nat, ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B (incEdge h j)=A j) ∧
      (∀ v : Fin e, v≠Rectangle.inc h o → ∀ i≤t,
        (m:Int)≤B ⟨Rectangle.inc h o,v,E+i⟩ ∧ (m:Int)≤B ⟨v,Rectangle.inc h o,E+i⟩) ∧
      (∀ j : Edge e, j.src≠Rectangle.inc h o → j.dst≠Rectangle.inc h o →
        d≤j.src.val ∨ d≤j.dst.val → B j=0) := by
  let M := m*e+m
  obtain ⟨L,win⟩ := both_persistent_windows a f hz hy seed oseed grow ogrow M
  refine ⟨L,fun E hE t => ?_⟩
  obtain ⟨C,p,cf,cfix,_,inWin,outWin⟩ := win E hE t
  let K := repeatList m (reqEntrances h o E t)
  let R : Counts e := fun j=>if d≤j.src.val ∧ j.dst=Rectangle.inc h o ∧ E≤j.extra ∧ j.extra≤E+t then m else 0
  let S : Counts d := fun j=>if j.src=o ∧ j.dst≠o ∧ E≤j.extra ∧ j.extra≤E+t then m else 0
  let v := Rectangle.inc h o
  have mm : m≤M := by dsimp [M]; omega
  have hk (j : Edge e) (mem : j∈K) : j.src=v ∧ d≤j.dst.val ∧ E≤j.extra ∧ j.extra≤E+t :=
    req_mem h o E t j (repeat_mem mem)
  have hK (j : Edge e) (mem : j∈K) : j.src=v ∧ d≤j.dst.val :=
    ⟨(hk j mem).1,(hk j mem).2.1⟩
  have rg : Good R := by intro j; unfold R; split <;> omega
  have rf : IsolateShort.FiniteTable R := by
    refine ⟨E+t,fun j hj => ?_⟩
    unfold R
    rw [if_neg (fun h => by omega)]
  have rs (j : Edge e) (h : ¬(d≤j.src.val ∧ j.dst=v)) : R j=0 := by
    unfold R
    rw [if_neg (fun z => h ⟨z.1,z.2.1⟩)]
  have xCap (i : Edge e) (_ : i∈K) (s : Nat) : R ⟨i.dst,v,s⟩≤C ⟨u,o,s⟩ := by
    unfold R
    split
    next z =>
      have lo : E≤s := z.2.2.1
      have hi : s≤E+t := z.2.2.2
      have eqs : E+(s-E)=s := by omega
      have w := outWin u ne (s-E) (by omega)
      rw [eqs] at w
      exact Int.le_trans (Int.ofNat_le.mpr mm) w
    next => exact p.good _
  have sg : Good S := by intro j; unfold S; split <;> omega
  have cap (j : Edge d) : S j+multiplicity (payList (o:=o) u K) j≤C j := by
    by_cases hz : j.src=o ∧ j.dst≠o ∧ E≤j.extra ∧ j.extra≤E+t
    · have eq : j=⟨o,j.dst,E+(j.extra-E)⟩ := Edge.ext hz.1 rfl (by change j.extra=E+(j.extra-E); omega)
      have w := inWin j.dst hz.2.1 (j.extra-E) (by omega)
      rw [←eq] at w
      have ml := repeat_tag_cost h o u E t m j
      change multiplicity (payList (o:=o) u K) j≤((m*e:Nat):Int) at ml
      simp only [S,hz]
      have z : ((m*e+m:Nat):Int)=(M:Int) := rfl
      omega
    · have nopay : j∉payList (o:=o) u K := by
        intro mem
        obtain ⟨i,im,eq⟩ := List.mem_map.mp mem
        have aa := hk i im
        subst j
        exact hz ⟨rfl,ne,aa.2.2.1,aa.2.2.2⟩
      simp only [S,hz,if_false,multiplicity_zero nopay,Int.zero_add]
      exact p.good _
  obtain ⟨B,g,b,bf,bkeep,bfix,bres,bsource,bdest⟩ :=
    RankReserve.realizes (h:=h) (u:=u) (K:=K) p.good cf ne hK rg rf rs xCap sg cap
  obtain ⟨p',pk⟩ := p.action
  let q : RankTiling.Iso (lab A) (lab C) := .ofSame p'
  have qkeep : RankTiling.Keeps o o q := fun _ h _ => pk.visit h _
  refine ⟨B,q.comp g,b,bf,qkeep.comp bkeep,
    fun j hs ht => (bfix j hs).trans (cfix j hs ht),?_,?_⟩
  · intro w nw i ti
    by_cases old : w.val<d
    · let w' : Fin d := ⟨w.val,old⟩
      have eq : Rectangle.inc h w'=w := rfl
      have nne : w'≠o := fun e => nw (eq.symm.trans (congrArg (Rectangle.inc h) e))
      have ex : (⟨v,w,E+i⟩ : Edge e)=incEdge h ⟨o,w',E+i⟩ := Edge.ext rfl eq.symm rfl
      have ey : (⟨w,v,E+i⟩ : Edge e)=incEdge h ⟨w',o,E+i⟩ := Edge.ext eq.symm rfl rfl
      rw [ex,ey,bfix ⟨w',o,E+i⟩ nne]
      have res := bres ⟨o,w',E+i⟩ nne
      have ru : S ⟨o,w',E+i⟩=(m:Int) := by
        unfold S
        rw [if_pos ⟨rfl,nne,by change E≤E+i; omega,by change E+i≤E+t; omega⟩]
      rw [ru] at res
      have z := outWin w' nne i ti
      exact ⟨res,Int.le_trans (Int.ofNat_le.mpr mm) z⟩
    · have hnew : d≤w.val := by omega
      rw [bdest _ hnew,bsource _ hnew]
      have g := req_all h o E t w hnew i ti
      have low := repeat_mult_lower m g
      have val : R ⟨w,v,E+i⟩=(m:Int) := by
        unfold R
        rw [if_pos ⟨hnew,rfl,by change E≤E+i; omega,by change E+i≤E+t; omega⟩]
      rw [val]
      change (m:Int)≤multiplicity K ⟨Rectangle.inc h o,w,E+i⟩ ∧ (m:Int)≤(m:Int)
      exact ⟨low,Int.le_refl _⟩
  · intro j hs ht hh
    rcases hh with sx|tx
    · rw [bsource _ sx,rs _ (fun h => ht h.2)]
    · rw [bdest _ tx,multiplicity_zero (fun m => hs (hk j m).1)]


#print axioms realizes_persistent_rich
end SFTDimension.HubPaddingSupply.UniformPadding

namespace SFTDimension.HubPaddingSupply.DeletedGrowth
open Rectangle IsolateShort RankTiling Frontier Bipartite
variable {d q : Nat} {A : Counts d} {o : Fin d} {σ : Fin q→Fin d}
theorem primitive_padding_persistent_rich {e : Nat} (h : d≤e) (m : Nat)
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (inj : ∀ i j, σ i=σ j → i=j) (avoid : ∀ i, σ i≠o)
    (cover : ∀ v, v≠o → ∃ j, σ j=v)
    (hp : Primitive (deleted a σ)) (b : BridgeGrowth.Branching (deleted a σ))
    {i j : Fin q} {k l : Nat} (sx : 0<A ⟨o,σ i,k⟩) (sy : 0<A ⟨σ j,o,l⟩) :
    ∃ L, ∀ E≥L, ∀ t : Nat, ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B (RankTiling.incEdge h j)=A j) ∧
      (∀ v : Fin e, v≠Rectangle.inc h o → ∀ r≤t,
        (m:Int)≤B ⟨Rectangle.inc h o,v,E+r⟩ ∧ (m:Int)≤B ⟨v,Rectangle.inc h o,E+r⟩) ∧
      (∀ j : Edge e, j.src≠Rectangle.inc h o → j.dst≠Rectangle.inc h o →
        d≤j.src.val ∨ d≤j.dst.val → B j=0) := by
  let x (v : Fin d) : Nat := if v=σ i then 1 else 0
  let y (v : Fin d) : Nat := if v=σ j then 1 else 0
  have xz : x o=0 := by simp [x,Ne.symm (avoid i)]
  have yz : y o=0 := by simp [y,Ne.symm (avoid j)]
  have xcap (v : Fin d) : (x v:Int)≤A ⟨o,v,k⟩ := by
    unfold x
    split
    · next eq => subst v; omega
    · exact a _
  have ycap (v : Fin d) : (y v:Int)≤A ⟨v,o,l⟩ := by
    unfold y
    split
    · next eq => subst v; omega
    · exact a _
  have g : Abundant A o x := abundant_of_primitive a inj avoid cover hp b ⟨i,by simp [x]⟩
  have g' : Abundant (transpose A) o y := abundant_of_primitive (fun k => a k.rev) inj avoid cover
    (reverse_primitive a σ hp) (reverse_branching a σ b) ⟨j,by simp [y]⟩
  exact UniformPadding.realizes_persistent_rich h m a f (avoid i) xz yz xcap ycap g g'


#print axioms primitive_padding_persistent_rich
end SFTDimension.HubPaddingSupply.DeletedGrowth
