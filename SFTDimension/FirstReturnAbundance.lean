import SFTDimension.FiniteNamedGraph

/-! Inject the actual named paths in a chart's hub deletion into
first-return loops by fixing one unit entrance and exit. -/
namespace SFTDimension.ReturnRenewal
namespace Card
variable {α : Type} {a b : Nat}

private theorem fit (map : Fin a → Fin b) (fi : Function.Injective map) : a≤b := by
  have aux : ∀ L : List (Fin b), (∀ i, map i ∈ L) → a ≤ L.length := by
    induction a with
    | zero => intro L _; omega
    | succ a ih =>
      intro L mem
      let z : Fin (a+1) := ⟨a,by omega⟩
      let q := fun i : Fin a => map i.castSucc
      have inj : Function.Injective q := fun _ _ e => Fin.castSucc_inj.mp (fi e)
      have good (i : Fin a) : q i ∈ L.erase (map z) := by
        have ne : map i.castSucc ≠ map z := fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val (fi e))
        exact (List.mem_erase_of_ne ne).mpr (mem _)
      have h := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at h
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i=>List.mem_finRange _)

theorem finite_le (f : Fin a → α) (inj : Function.Injective f) (card : Card α b) : a≤b := by
  obtain ⟨g,gi,gs⟩ := card
  let map (i : Fin a) := Classical.choose (gs (f i))
  have eq (i : Fin a) : g (map i)=f i := Classical.choose_spec (gs (f i))
  have fi : Function.Injective map := fun i j e=>inj ((eq i).symm.trans ((congrArg g e).trans (eq j)))
  exact fit map fi

end Card

open Rectangle Bipartite CommonHubCount HubPaddingSupply.DeletedGrowth
namespace UnitChart

variable {G : Graph} {r q m : Nat} (C : UnitChart G r) (σ : Fin q→Fin r)
abbrev deletion := deleted C.good σ

theorem deletion_mult (i j : Fin q) : mult (C.deletion σ) i j=C.count (σ i) (σ j) := by
  rw [deleted_mult]
  unfold table
  simp

def deletedLabel (a : Arrow (C.deletion σ)) : {a' : G.Label // G.step (C.vertex (σ a.src)) a' (C.vertex (σ a.dst))} :=
  C.name _ _ (Fin.cast (C.deletion_mult σ _ _) a.copy)

theorem deletedLabel_inj (a b : Arrow (C.deletion σ))
    (src : a.src=b.src) (dst : a.dst=b.dst)
    (label : (C.deletedLabel σ a).val=(C.deletedLabel σ b).val) : a=b := by
  obtain ⟨v,w,i⟩ := a
  obtain ⟨x,y,j⟩ := b
  change v=x at src; change w=y at dst
  subst x; subst y
  have e := C.name_inj (σ v) (σ w) (Subtype.ext label)
  have ij : i=j := Fin.ext (congrArg (fun z : Fin (C.count (σ v) (σ w))=>z.val) e)
  subst j; rfl

variable {u v : Fin q}
variable (inLabel outLabel : G.Label)
variable (inStep : G.step G.hub inLabel (C.vertex (σ u)))
  (outStep : G.step (C.vertex (σ v)) outLabel G.hub)

def liftVertex (p : Arrow ((C.deletion σ).pow m)) (i : Fin (m+3)) : G.Vertex :=
  if hz : i.val=0 then G.hub else if hm : i.val=m+2 then G.hub else
    C.vertex (σ (CommonHubCount.vertex p ⟨i.val-1,by have := i.isLt; omega⟩))

def liftWord (p : Arrow ((C.deletion σ).pow m)) (i : Fin (m+2)) : G.Label :=
  if hz : i.val=0 then inLabel else if hm : i.val=m+1 then outLabel else
    (C.deletedLabel σ (CommonHubCount.read p ⟨i.val-1,by have := i.isLt; omega⟩)).val

def liftLoop (p : Arrow ((C.deletion σ).pow m)) (src : p.src=u) (dst : p.dst=v) :
    Loop G (m+2) where
  vertex := C.liftVertex σ p
  word := C.liftWord σ inLabel outLabel p
  start := by simp [liftVertex]
  stop := by simp [liftVertex]
  next i := by
    change G.step (C.liftVertex σ p ⟨i.val,by omega⟩) (C.liftWord σ inLabel outLabel p i)
      (C.liftVertex σ p ⟨i.val+1,by omega⟩)
    by_cases zero : i.val=0
    · simp [liftVertex,liftWord,zero,vertex_first,src,inStep]
    · by_cases last : i.val=m+1
      · simp [liftVertex,liftWord,last,vertex_last,dst,outStep]
      · have lt : i.val-1<m := by have := i.isLt; omega
        have v0 : C.liftVertex σ p ⟨i.val,by omega⟩=C.vertex (σ (CommonHubCount.vertex p ⟨i.val-1,by omega⟩)) := by
          unfold liftVertex
          rw [dif_neg (show (⟨i.val,by omega⟩ : Fin (m+3)).val≠0 from zero),
            dif_neg (show (⟨i.val,by omega⟩ : Fin (m+3)).val≠m+2 by change i.val≠m+2; have := i.isLt; omega)]
        have v1 : C.liftVertex σ p ⟨i.val+1,by omega⟩=C.vertex (σ (CommonHubCount.vertex p ⟨i.val,by omega⟩)) := by
          unfold liftVertex
          rw [dif_neg (show (⟨i.val+1,by omega⟩ : Fin (m+3)).val≠0 by simp),
            dif_neg (show (⟨i.val+1,by omega⟩ : Fin (m+3)).val≠m+2 by change i.val+1≠m+2; omega)]
          congr 2
        have a : C.liftWord σ inLabel outLabel p i=(C.deletedLabel σ (CommonHubCount.read p ⟨i.val-1,lt⟩)).val := by
          simp [liftWord,zero,last]
        rw [v0,v1,a]
        have e0 := read_src p ⟨i.val-1,lt⟩
        have e1 : (CommonHubCount.read p ⟨i.val-1,lt⟩).dst=CommonHubCount.vertex p ⟨i.val,by omega⟩ := by
          rw [read_dst]; congr 1; exact Fin.ext (by change i.val-1+1=i.val; omega)
        have pe : ((CommonHubCount.read p ⟨i.val-1,lt⟩).src,(CommonHubCount.read p ⟨i.val-1,lt⟩).dst)=
            (CommonHubCount.vertex p ⟨i.val-1,by omega⟩,CommonHubCount.vertex p ⟨i.val,by omega⟩) :=
          Prod.ext e0 e1
        exact Eq.mp (congrArg (fun z : Fin q × Fin q=>G.step (C.vertex (σ z.1))
          (C.deletedLabel σ (CommonHubCount.read p ⟨i.val-1,lt⟩)).val (C.vertex (σ z.2))) pe)
          (C.deletedLabel σ (CommonHubCount.read p ⟨i.val-1,lt⟩)).property

def plant (avoid : ∀ i, σ i≠C.hub)
    (a : Fin (mult ((C.deletion σ).pow m) u v)) : First G (m+2) := by
  let p : Arrow ((C.deletion σ).pow m) := ⟨u,v,a⟩
  refine ⟨C.liftLoop σ inLabel outLabel inStep outStep p rfl rfl,by omega,?_⟩
  intro j hp hs eq
  change C.liftVertex σ p j=G.hub at eq
  unfold liftVertex at eq
  rw [dif_neg (by omega),dif_neg (by omega)] at eq
  exact avoid _ (C.vertex_inj (eq.trans C.hub_eq.symm))

theorem plant_inj (avoid : ∀ i, σ i≠C.hub) (inj : Function.Injective σ) :
    Function.Injective (C.plant σ inLabel outLabel inStep outStep avoid (m:=m)) := by
  intro a b eq
  let p : Arrow ((C.deletion σ).pow m) := ⟨u,v,a⟩
  let q : Arrow ((C.deletion σ).pow m) := ⟨u,v,b⟩
  have vEq (i : Fin (m+1)) : CommonHubCount.vertex p i=CommonHubCount.vertex q i := by
    have e := congrArg (fun x : First G (m+2)=>x.val.vertex ⟨i.val+1,by omega⟩) eq
    change C.liftVertex σ p ⟨i.val+1,by omega⟩=C.liftVertex σ q ⟨i.val+1,by omega⟩ at e
    have small : i.val≠m+1 := by have := i.isLt; omega
    unfold liftVertex at e
    simp [small] at e
    exact inj (C.vertex_inj e)
  have wEq (i : Fin m) : CommonHubCount.read p i=CommonHubCount.read q i := by
    have e := congrArg (fun x : First G (m+2)=>x.val.word ⟨i.val+1,by omega⟩) eq
    change C.liftWord σ inLabel outLabel p ⟨i.val+1,by omega⟩=
      C.liftWord σ inLabel outLabel q ⟨i.val+1,by omega⟩ at e
    have small : i.val≠m := by have := i.isLt; omega
    unfold liftWord at e
    simp [small] at e
    apply C.deletedLabel_inj σ
    · rw [read_src,read_src,vEq]
    · rw [read_dst,read_dst,vEq]
    · exact e
  have pq : p=q := read_ext rfl wEq
  exact Fin.ext (congrArg (fun z : Arrow ((C.deletion σ).pow m)=>z.copy.val) pq)

include inStep outStep in
/-- Once an actual hub deletion is primitive and branching, every
fixed finite first-return menu demand is met at all sufficiently
large exact lengths. One entrance/exit pair of named unit edges is
enough. This conclusion requires no Perron-root estimates. -/
theorem first_eventual_rich (avoid : ∀ i, σ i≠C.hub) (inj : Function.Injective σ)
    (prim : Primitive (C.deletion σ)) (branch : BridgeGrowth.Branching (C.deletion σ))
    (f : Nat→Nat) (counts : ∀ k, Card (First G k) (f k)) (target : Nat) :
    ∃ L, ∀ k≥L, target≤f k := by
  obtain ⟨L,hL⟩ := BridgeGrowth.powers_large prim branch target
  refine ⟨L+2,fun k hk=>?_⟩
  have e : k-2+2=k := by omega
  have lo : target≤mult ((C.deletion σ).pow (k-2)) u v := hL _ (by omega) _ _
  have fc := counts (k-2+2)
  have bound := Card.finite_le
    (C.plant σ inLabel outLabel inStep outStep avoid (m:=k-2))
    (C.plant_inj σ inLabel outLabel inStep outStep avoid inj) fc
  rw [e] at bound
  exact Nat.le_trans lo bound

end UnitChart
end SFTDimension.ReturnRenewal
