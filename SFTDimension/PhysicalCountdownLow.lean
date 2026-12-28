import SFTDimension.PhysicalCountdownTable
import SFTDimension.Relative

/-! Common protected periodic coordinates on the reflected countdown.
A retained edge has the identical vertex and parallel-copy key, not just
a relabelled orbit. Weighted starts at the same time determine all keys.
This permits transferring the *relative* SG of a physical map without
claiming that either individual numbering chart has zero SG. -/
namespace SFTDimension.PhysicalCountdown.Low
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown Signed.PrefixBasis
open Periodic PeriodicAction OrbitCount PeriodBound
noncomputable section
open Classical
variable {d H : Nat} (pos : 0<H)
variable (r s : Fin d → Fin d → Fin H → Nat)

def akey {m : Nat} {A : Mat m m} (a : Arrow A) := (a.src,a.dst,a.copy.val)

theorem akey_inj {m : Nat} {A : Mat m m} : Function.Injective (akey (A:=A)) := by
  intro a b h
  cases a; cases b
  simp [akey] at h
  rcases h with ⟨rfl,rfl,h⟩
  congr 1
  exact Fin.ext h

def keys {m : Nat} {A : Mat m m} (x : Point A) (i : Int) := akey (x.word i)

theorem keys_inj {m : Nat} {A : Mat m m} : Function.Injective (keys (A:=A)) := by
  intro x y he
  apply Point.ext; funext i
  exact akey_inj (congrFun he _)

def nkey (a : Name r) := (edge r a,a.2.2.2.val)

theorem arrow_keys (p : Phase (edge r)) (q : Phase (edge s))
    (he : nkey r p.letter = nkey s q.letter) (ho : p.offset=q.offset) :
    akey (phaseArrow pos r p)=akey (phaseArrow pos s q) := by
  have src : p.letter.2.1=q.letter.2.1 := congrArg (fun z : Edge d × Nat=>z.1.src) he
  have dst : p.letter.1=q.letter.1 := congrArg (fun z : Edge d × Nat=>z.1.dst) he
  have dur : p.letter.2.2.1.val=q.letter.2.2.1.val := congrArg (fun z : Edge d × Nat=>z.1.extra) he
  have cop : p.letter.2.2.2.val=q.letter.2.2.2.val := congrArg Prod.snd he
  have ps : phaseSrc pos r p=phaseSrc pos s q := by
    by_cases hz : p.offset=0
    · simp [phaseSrc,hz,←ho,src]
    · apply equal_of_coords pos <;> simp [phaseSrc,hz,←ho,dst,dur]
  have pt : phaseDst r p=phaseDst s q := by
    apply equal_of_coords pos <;> simp [phaseDst,dst,dur,ho]
  simp only [akey,phase_src,phase_dst,ps,pt]
  by_cases z : p.offset=0
  · rw [phaseArrow,phaseArrow,dif_pos z,dif_pos (ho.symm.trans z)]
    rw [show (depart pos r p.letter).copy.val=(depart pos s q.letter).copy.val from cop]
  · rw [phaseArrow,phaseArrow,dif_neg z,dif_neg (fun e=>z (ho.trans e))]
    rfl

/-- A one-way matching of named departures already determines the entire
countdown point, because every integer has a covering departure. -/
theorem keys_of_starts (x : Point (graph pos r)) (y : Point (graph pos s))
    (matching : ∀ i a,starts pos r x i a → ∃ b,starts pos s y i b ∧ nkey s b=nkey r a) :
    keys x=keys y := by
  funext i
  obtain ⟨j,a,ha,lo,hi⟩ := (tiled pos r x).cover i
  obtain ⟨b,hb,hkey⟩ := matching j a ha
  have llen : (edge s b).len=(edge r a).len := congrArg (fun t : Edge d × Nat=>t.1.len) hkey
  have zx : UnitPhase.starts (toSeq pos r x) j a := by rw [starts_toSeq]; exact ha
  have zy : UnitPhase.starts (toSeq pos s y) j b := by rw [starts_toSeq]; exact hb
  have px := start_cover_phase (toSeq pos r x) zx lo hi
  have py := start_cover_phase (toSeq pos s y) zy lo (by rwa [llen])
  have z : akey (phaseArrow pos r ((toSeq pos r x).word i)) = akey (phaseArrow pos s ((toSeq pos s y).word i)) := by
    rw [px,py]
    exact arrow_keys pos r s _ _ hkey.symm rfl
  have ex := congrArg (fun t : Point (graph pos r)=>akey (t.word i)) (point_seq pos r x)
  have ey := congrArg (fun t : Point (graph pos s)=>akey (t.word i)) (point_seq pos s y)
  exact ex.symm.trans (z.trans ey)

theorem graded : CoGraded (graph pos r) (level pos) := by
  intro a
  by_cases z : level pos a.src=0
  · exact .inl z
  · have e := tick_exact pos r a (Nat.pos_of_ne_zero z)
    have he := congrArg (fun t : Arrow (graph pos r)=>level pos t.dst) e
    change level pos (coord (chain pos a.src) ⟨level pos a.src-1,_⟩)=level pos a.dst at he
    simp at he
    exact .inr (by omega)

def short (K : Nat) := cotruncate (level pos) (graph pos r) K

theorem short_eq {K : Nat} (h : ∀ (i j : Fin d) (h : Fin H),h.val<K → r i j h=s i j h) :
    short pos r K = short pos s K := by
  apply Signed.mat_ext
  intro u v
  simp only [short,cotruncate,mult_matrix]
  split
  next ret =>
    simp only [mult_graph]
    by_cases z : level pos u=0
    · have hlt : level pos v<K := by simpa [coretain,retain,z] using ret
      simp [entries,z,h _ _ (TwoTailBoundary.second pos v) hlt]
    · simp [entries,z]
  · rfl

/-- At every retained parallel edge set the ordinal copy index is unchanged
under the order-preserving truncation embedding. -/
theorem trunc_key {m K : Nat} (A : Mat m m) (level : Fin m→Nat)
    (a : Arrow (cotruncate level A K)) :
    akey ((cotruncEmbedding level A K).arrow a) = akey a := by
  let E := cotruncEmbedding level A K
  have h : coretain level K a.src a.dst = true := by
    have b := a.copy.isLt
    simp only [cotruncate,mult_matrix] at b
    split at b
    · assumption
    · omega
  have t := E.ordered a.src a.dst
  have keep : ∀ b : Arrow A,b∈arrows A a.src a.dst → E.keep b=true := by
    intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    rw [cotruncEmbedding_keep]
    exact h
  rw [List.filter_eq_self.mpr keep] at t
  have he := congrArg (fun l : List (Arrow A)=> l[a.copy.val]?) t
  have b : a.copy.val < mult A a.src a.dst := by
    have ha := a.copy.isLt
    simp only [cotruncate,mult_matrix,if_pos h] at ha
    exact ha
  have p : a.copy.val < (arrows (cotruncate level A K) a.src a.dst).length := by simp [arrows]
  have q : a.copy.val < (arrows A a.src a.dst).length := by simp [arrows,b]
  dsimp only at he
  rw [List.getElem?_map,List.getElem?_eq_getElem p,List.getElem?_eq_getElem q] at he
  have ev := Option.some.inj he
  have av : (arrows (cotruncate level A K) a.src a.dst)[a.copy.val]'p = a := by
    simp [arrows]
  rw [av] at ev
  have bv : (arrows A a.src a.dst)[a.copy.val]'q = (⟨a.src,a.dst,⟨a.copy.val,b⟩⟩ : Arrow A) := by
    simp [arrows]
  rw [bv] at ev
  have ec : (E.arrow a).copy.val=a.copy.val := congrArg (fun a : Arrow A=>a.copy.val) ev
  change ((E.arrow a).src,(E.arrow a).dst,(E.arrow a).copy.val)=(a.src,a.dst,a.copy.val)
  exact Prod.ext (E.src a) (Prod.ext (E.dst a) ec)

theorem embedded_keys {m K : Nat} (A : Mat m m) (level : Fin m→Nat)
    (x : Point (cotruncate level A K)) :
    keys ((cotruncEmbedding level A K).point x)=keys x := funext fun i=>trunc_key A level (x.word i)

theorem short_count {K n : Nat} (he : short pos r K = short pos s K) (hn : n≤K) :
    count (graph pos r) n=count (graph pos s) n :=
  co_common_counts _ (graded pos r) (graded pos s) he hn

private theorem decode_cast {m n : Nat} {A B : Mat m m} (h : A=B) (p : PeriodicAction.Index A n) :
    keys (OrbitCount.decode A n p).val = keys (OrbitCount.decode B n (reindex (congrArg (fun A=>count A n) h) p)).val := by cases h; rfl

/-- Identical low periodic coordinates correspond exactly to identical
arrow keys at the same time. Independent lifts of the high coefficients
therefore require no discretionary phase origin. -/
theorem decode_keys {K n : Nat} (he : short pos r K = short pos s K) (hn : n≤K)
    (p : PeriodicAction.Index (graph pos r) n) :
    keys (OrbitCount.decode (graph pos r) n p).val =
      keys (OrbitCount.decode (graph pos s) n (reindex (short_count pos r s he hn) p)).val := by
  let E := cotruncEmbedding (level pos) (graph pos r) K
  let F := cotruncEmbedding (level pos) (graph pos s) K
  have ea := Embed.inactive_count E (cotrunc_active _ (graded pos r) hn)
  have eb := Embed.inactive_count F (cotrunc_active _ (graded pos s) hn)
  let q := reindex ea.symm p
  have p1 : p=reindex ea q := (reindex_back ea.symm p).symm
  let t := reindex (congrArg (fun A => count A n) he) q
  have p2 : reindex (short_count pos r s he hn) p=reindex eb t := by
    exact Prod.ext (Fin.ext rfl) rfl
  rw [p2,p1,←Embed.inactive_decode E (cotrunc_active _ (graded pos r) hn),
    ←Embed.inactive_decode F (cotrunc_active _ (graded pos s) hn),embedded_keys,embedded_keys]
  exact decode_cast he q

theorem coordinate_match {K n : Nat} (he : short pos r K = short pos s K) (hn : n≤K)
    (p : PeriodicAction.Index (graph pos r) n) (q : PeriodicAction.Index (graph pos s) n)
    (keyeq : keys (OrbitCount.decode (graph pos r) n p).val = keys (OrbitCount.decode (graph pos s) n q).val) :
    reindex (short_count pos r s he hn) p=q := by
  apply decode_injective _ _
  apply Subtype.ext
  apply keys_inj
  exact (decode_keys pos r s he hn p).symm.trans keyeq

#print axioms keys_of_starts
#print axioms trunc_key
#print axioms decode_keys
#print axioms coordinate_match
end
end SFTDimension.PhysicalCountdown.Low
