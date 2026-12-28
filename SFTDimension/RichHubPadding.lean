import SFTDimension.HubPaddingSupply

/-! Initial hub padding with fixed multiplicity at every tagged
connector, including ordinary rank-alignment ports. The multiplicity is
chosen before the later short-cycle extraction and is inherited by it. -/
namespace SFTDimension.HubPaddingSupply
open Rectangle IsolateShort RankTiling Frontier RankReserve
namespace UniformPadding
variable {d e : Nat} {A : Counts d} {o : Fin d}

def repeatList {α : Type} (m : Nat) (L : List α) : List α :=
  match m with
  | 0 => []
  | k+1 => L ++ repeatList k L

theorem repeat_length {α : Type} (m : Nat) (L : List α) :
    (repeatList m L).length = m*L.length := by
  induction m with
  | zero => simp [repeatList]
  | succ k ih => rw [repeatList,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem repeat_mem {α : Type} {a : α} {m : Nat} {L : List α} (g : a∈repeatList m L) :
    a∈L := by
  induction m with
  | zero => simp [repeatList] at g
  | succ k ih =>
    rw [repeatList,List.mem_append] at g
    exact g.elim id ih

theorem mult_append (L K : List (Edge d)) (j : Edge d) :
    multiplicity (L++K) j=multiplicity L j + multiplicity K j := by
  induction L with
  | nil => simp [multiplicity]
  | cons i l ih => simp only [List.cons_append,multiplicity,ih]; omega

theorem mult_repeat (m : Nat) (L : List (Edge d)) (j : Edge d) :
    multiplicity (repeatList m L) j=(m:Int)*multiplicity L j := by
  induction m with
  | zero => simp [repeatList,multiplicity]
  | succ k ih => rw [repeatList,mult_append,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem repeat_mult_lower (m : Nat) {L : List (Edge d)} {j : Edge d}
    (g : j∈L) : (m:Int)≤multiplicity (repeatList m L) j := by
  rw [mult_repeat]
  have z := multiplicity_pos g
  have a : (1:Int)≤multiplicity L j := by omega
  have b := Int.mul_le_mul_of_nonneg_left a (Int.natCast_nonneg m)
  simpa using b

/-- Fix the desired multiplicity (m) before choosing the common scale.
Only the initial finite board and this multiplicity enter the required
window abundance. Both old and newly aligned vertices get all the
specified connectors with multiplicity at least (m). -/
theorem realizes_rich {x y : Fin d → Nat} {k l : Nat} {u : Fin d}
    (h : d≤e) (m t : Nat)
    (a : Good A) (f : IsolateShort.FiniteTable A) (ne : u≠o)
    (pred : InPred A o) (opred : InPred (transpose A) o)
    (hz : x o=0) (hy : y o=0)
    (seed : ∀ v, (x v:Int)≤A ⟨o,v,k⟩) (oseed : ∀ v, (y v:Int)≤A ⟨v,o,l⟩)
    (grow : Abundant A o x) (ogrow : Abundant (transpose A) o y) :
    ∃ L, ∀ E≥L, ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → B (incEdge h j)=A j) ∧
      (∀ v : Fin e, v≠Rectangle.inc h o → ∀ i≤t,
        (m:Int)≤B ⟨Rectangle.inc h o,v,E+i⟩ ∧ (m:Int)≤B ⟨v,Rectangle.inc h o,E+i⟩) ∧
      (∀ j : Edge e, j.src≠Rectangle.inc h o → j.dst≠Rectangle.inc h o →
        d≤j.src.val ∨ d≤j.dst.val → B j=0) := by
  let M := m*(e*(t+1))+m
  obtain ⟨L,win⟩ := both_windows a f pred opred hz hy seed oseed grow ogrow M t
  refine ⟨L,fun E hE => ?_⟩
  obtain ⟨C,p,cf,cfix,_,inWin,outWin⟩ := win E hE
  let K := repeatList m (reqEntrances h o E t)
  let R : Counts e := fun j=>if d≤j.src.val ∧ j.dst=Rectangle.inc h o ∧ E≤j.extra ∧ j.extra≤E+t then m else 0
  let S : Counts d := fun j=>if j.src=o ∧ j.dst≠o ∧ E≤j.extra ∧ j.extra≤E+t then m else 0
  let v := Rectangle.inc h o
  have mm : m≤M := by dsimp [M]; omega
  have ML : K.length≤m*(e*(t+1)) := by
    unfold K; rw [repeat_length]
    exact Nat.mul_le_mul_left m (req_length h o E t)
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
      have ml := mult_length (payList (o:=o) u K) j
      rw [show (payList (o:=o) u K).length=K.length from List.length_map _] at ml
      simp only [S,hz]
      have z : ((K.length+m:Nat):Int)≤(M:Int) := Int.ofNat_le.mpr (by dsimp [M]; omega)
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

#print axioms realizes_rich
end UniformPadding
end SFTDimension.HubPaddingSupply

namespace SFTDimension.HubPaddingSupply.DeletedGrowth
open Rectangle IsolateShort RankTiling Frontier Bipartite
variable {d q : Nat} {A : Counts d} {o : Fin d} {σ : Fin q→Fin d}
theorem primitive_padding_rich {e : Nat} (h : d≤e) (m t : Nat)
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (inj : ∀ i j, σ i=σ j → i=j) (avoid : ∀ i, σ i≠o)
    (cover : ∀ v, v≠o → ∃ j, σ j=v)
    (hp : Primitive (deleted a σ)) (b : BridgeGrowth.Branching (deleted a σ))
    {i j : Fin q} {k l : Nat} (sx : 0<A ⟨o,σ i,k⟩) (sy : 0<A ⟨σ j,o,l⟩) :
    ∃ L, ∀ E≥L, ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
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
  exact UniformPadding.realizes_rich h m t a f (avoid i) (pred_of_abundant a xz g)
    (pred_of_abundant (fun k => a k.rev) yz g') xz yz xcap ycap g g'


#print axioms primitive_padding_rich
end SFTDimension.HubPaddingSupply.DeletedGrowth
