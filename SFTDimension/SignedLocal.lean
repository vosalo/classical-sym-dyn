import SFTDimension.SignedStats

/-!
Congruence of actual edge costs. Simultaneously mark the copies at all
pairs of vertices in both factors by a common set of N colours. Leave
the initial remainder unmarked and assign all N colours once to each
subsequent packet of N labels. Retaining k colours therefore gives
multiplicity r + k q at every entry N q + r. The orbit-pair weights
are unchanged and each such term tests at most 4n colours.
-/

namespace SFTDimension.Signed
open Periodic PeriodicAction OrbitCount Bipartite LocalCost
variable {d e m n N : Nat} {R U : Mat d e} {S V : Mat e d}

def matrix (x : Fin d → Fin e → Nat) : Mat d e :=
  Mat.fromRows (fun i j => x i j) (fun _ _ => Int.natCast_nonneg _)

@[simp] theorem mult_matrix (x : Fin d → Fin e → Nat) (i j) :
    mult (matrix x) i j = x i j := by simp [mult,matrix,Mat.fromRows_unit]

theorem mat_ext (h : ∀ i j, mult R i j = mult U i j) : R = U := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [← mult_cast,← mult_cast,h]

def trim (N k : Nat) (R : Mat d e) : Mat d e :=
  matrix fun i j => mult R i j % N + (mult R i j / N) * k

theorem trim_full (N : Nat) (R : Mat d e) : trim N N R = R := by
  apply mat_ext
  intro i j
  rw [trim,mult_matrix,Nat.mul_comm,Nat.mod_add_div]

def colours (N a : Nat) : List (List Nat) :=
  List.replicate (a % N) [] ++ (List.range (a / N)).flatMap
    (fun _ => (List.range N).map (fun i => [i]))

theorem colours_length (N a : Nat) : (colours N a).length = a := by
  simp only [colours,List.length_append,List.length_replicate,List.length_flatMap,
    List.length_map,List.map_const', List.length_range,List.sum_replicate_nat]
  rw [Nat.mul_comm,Nat.mod_add_div]

theorem colours_count (N a : Nat) (p : Test) :
    ((colours N a).filter (fun l => l.all p)).length =
      a % N + (a / N) * ((List.range N).filter p).length := by
  simp [colours,List.filter_append,List.filter_flatMap,
    List.filter_map,Function.comp_def,List.length_flatMap,List.map_const']

def paint (N : Nat) (x : Arrow R) : List Nat :=
  (colours N (mult R x.src x.dst)).get (x.copy.cast (colours_length _ _).symm)

theorem paint_small (N : Nat) (x : Arrow R) : (paint N x).length ≤ 1 := by
  have h : paint N x ∈ colours N (mult R x.src x.dst) := List.get_mem _ _
  rcases List.mem_append.mp h with h | h
  · have := (List.mem_replicate.mp h).2
    rw [this]; simp
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,he⟩ := List.mem_map.mp h
  rw [← he]; simp

theorem paint_list (N : Nat) (R : Mat d e) (i j) :
    (arrows R i j).map (paint N) = colours N (mult R i j) := by
  apply List.ext_getElem
  · simp [arrows,colours_length]
  · intros; simp [arrows,paint]

theorem paint_embed (N : Nat) (R : Mat d e) (p : Test) :
    ∃ E : Embed (trim N ((List.range N).filter p).length R) R,
      E.keep = fun x => (paint N x).all p := by
  apply submatrix
  intro i j
  have h := colours_count N (mult R i j) p
  rw [← paint_list,List.filter_map,List.length_map] at h
  rw [trim,mult_matrix]
  exact h.symm

def code (R : Mat d e) (S : Mat e d) := elementary (R:=R) (S:=S) rfl rfl

theorem square (E : Embed R U) (D : Embed S V) (x : Point (R.thenM S)) :
    (code U V).act ((E.prod D).point x) = (D.prod E).point ((code R S).act x) := by
  apply Point.ext
  funext i
  simp only [code,elementary,Bipartite.slide,Embed.point,Embed.prod,Embed.tile,unpack_pack]

def labels (N : Nat) (R : Mat d e) (S : Mat e d) (x : Arrow (R.thenM S)) :=
  paint N (unpack (R:=R) (S:=S) rfl x).left ++ paint N (unpack (R:=R) (S:=S) rfl x).right

theorem stats_series (N : Nat) (q : Bool) (R : Mat d e) (S : Mat e d) (hn : 0 < n) :
    ∃ c, ∀ k ≤ N,
      (stats q (action (code (trim N k R) (trim N k S)) n) hn : Int) =
        series c k 0 (4*n+1) := by
  apply newton _ (terms q (code R S) hn (labels N R S))
  · apply terms_small
    intro x
    rw [labels,List.length_append]
    exact Nat.add_le_add (paint_small _ _) (paint_small _ _)
  · intro p
    obtain ⟨E,hE⟩ := paint_embed N R p
    obtain ⟨D,hD⟩ := paint_embed N S p
    apply stats_read _ _ _ _ _ _ (square E D)
    intro x
    simp [Embed.prod,Embed.selected,hE,hD,labels]

theorem stats_mod (N : Nat) (q : Bool) (R : Mat d e) (S : Mat e d) (hn : 0 < n)
    (div : m * fact (4*n) ∣ N) :
    stats q (action (code R S) n) hn % m =
      stats q (action (code (trim N 0 R) (trim N 0 S)) n) hn % m := by
  obtain ⟨c,hc⟩ := stats_series N q R S hn
  have a := hc N (Nat.le_refl _)
  rw [trim_full,trim_full] at a
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,a,hc 0 (by omega)]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  exact series_congr (x:=N) (y:=0) (by exact div) (by omega) _ 0 _ (by omega)

def posCost (R : Mat d e) (S : Mat e d) (n : Nat) :=
  sg (action (code R S)) n

theorem trim_cost {J : Nat} (R : Mat d e) (S : Mat e d) (hn : 0 < n) (hJ : n ≤ J) :
    posCost R S n = posCost (trim (modulus J) 0 R) (trim (modulus J) 0 S) n := by
  let M := modulus J
  have hg : gyration (action (code R S) n) =
      gyration (action (code (trim M 0 R) (trim M 0 S)) n) :=
    stats_mod M false _ _ hn (modulus_dvd hn hJ)
  have hc : carry (fun i => sign (action (code R S) i)) n =
      carry (fun i => sign (action (code (trim M 0 R) (trim M 0 S)) i)) n := by
    apply Relative.carry_below
    intro i hi hin
    have div : 2 * fact (4*i) ∣ M :=
      Nat.mul_dvd_mul (Nat.dvd_trans (by decide : 2 ∣ fact 2) (fact_dvd (by omega)))
        (fact_dvd (by omega))
    have eq := stats_mod M true R S hi div
    simp only [stats,↓reduceIte] at eq
    simp only [sign,hi,↓reduceDIte,oddSign,eq]
  unfold posCost sg
  rw [hg,hc]

theorem local_congr {J : Nat}
    (h : ∀ i j, mult R i j % modulus J = mult U i j % modulus J)
    (g : ∀ i j, mult S i j % modulus J = mult V i j % modulus J)
    (hn : 0 < n) (hJ : n ≤ J) :
    posCost R S n = posCost U V n := by
  have e : trim (modulus J) 0 R = trim (modulus J) 0 U :=
    mat_ext fun i j => by simp [trim,h]
  have f : trim (modulus J) 0 S = trim (modulus J) 0 V :=
    mat_ext fun i j => by simp [trim,g]
  rw [trim_cost R S hn hJ,trim_cost U V hn hJ,e,f]

end SFTDimension.Signed
