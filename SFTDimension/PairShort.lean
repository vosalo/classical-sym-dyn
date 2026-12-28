import SFTDimension.PairStates
import SFTDimension.PairFull

/-! A bound on the shortest chain with a specified forward product.
An intermediate state records its square matrix and its remaining product.
A shorter realization of this state replaces the entire suffix. -/
namespace SFTDimension.ExactPair
open Bipartite BridgeTransport
variable {d e f k b : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

def Cost (B : Mat e e) (s : State e) (n : Nat) :=
  ∃ Q, PairedProduct s.C B s.G Q n

theorem short_aux (h : PairedProduct A B R S k) (hr : Full R) (U : Mat f d)
    (hu : ∀ t, ∃ i, 0 < mult U i t) (hb : mass (U.thenM R) ≤ b)
    (L : List (State e)) (cover : ∀ s ∈ states B b, ∀ n, n ≤ k → Cost B s n → s ∈ L) :
    ∃ Q m, m ≤ L.length ∧ PairedProduct A B R Q m := by
  classical
  induction k generalizing d A R S L with
  | zero => exact ⟨_,_,Nat.zero_le _,h⟩
  | succ k ih =>
    let s : State e := ⟨d,A,R⟩
    have mem : s ∈ states B b := in_states hb hu hr.1 (Mat.ext (funext h.se.forward))
    have present := cover s mem _ (Nat.le_refl _) ⟨S,h⟩
    by_cases earlier : ∃ n, n ≤ k ∧ Cost B s n
    · obtain ⟨n,le,Q,w⟩ := earlier
      have z : PairedProduct A B R (Q.thenM (A.pow (k-n))) k := by
        have q := w.padL (k-n)
        rw [Nat.add_sub_of_le le] at q
        exact q
      exact ih z hr U hu hb L (fun x hx m hm => cover x hx m (Nat.le_succ_of_le hm))
    obtain ⟨r,P,Q,G,H,rfl,rfl,t,p,g⟩ := full_peel h hr
    have col : ∀ j, ∃ i, 0 < mult (U.thenM P) i j := by
      intro j
      obtain ⟨l,y⟩ := p.2 j
      obtain ⟨i,x⟩ := hu l
      exact ⟨i,then_pos x y⟩
    have smaller : ∀ x ∈ states B b, ∀ m, m ≤ k → Cost B x m → x ∈ L.erase s := by
      intro x hx m hm a
      have ne : x ≠ s := fun eq => earlier ⟨m,hm,eq ▸ a⟩
      exact (List.mem_erase_of_ne ne).mpr (cover _ hx _ (Nat.le_succ_of_le hm) a)
    obtain ⟨T,m,le,w⟩ := ih t g (U.thenM P) col hb _ smaller
    rw [List.length_erase_of_mem present] at le
    have := List.length_pos_of_mem present
    exact ⟨_,1+m,by omega,(PairedProduct.edge (elementary_of_factors P Q rfl rfl)).append w⟩

theorem short_full (h : Product A B R) (hr : Full R) (le : mass R ≤ b) :
    ∃ Q m, m ≤ (states B b).length ∧ PairedProduct A B R Q m := by
  obtain ⟨S,k,w⟩ := PairedProduct.enrich h
  exact short_aux w hr (Mat.id d) (fun t => ⟨t,by simp [mult,Mat.id,unitVec]⟩)
    le _ (fun _ hx _ _ _ => hx)

#print axioms short_full
end SFTDimension.ExactPair
