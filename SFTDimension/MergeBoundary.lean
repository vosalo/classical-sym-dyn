import SFTDimension.TrackedMergeActual
import SFTDimension.PlaqueTransport

/-! The exact old-past/new-past relation for the weighted Merge. An
entrance into a merged interval is precisely the single boundary choice
where future letters can affect the past. This is the symbolic ingredient
in computing its geometric dimension action. -/
namespace SFTDimension.MergeBoundary
open Rectangle Merge
variable {d : Nat} {A : Counts d} {c : Letter A}

def AgreeBefore {α : Type} (X Y : Starts α) (k : Int) : Prop :=
  ∀ i : Int, i < k → ∀ a : α, X i a ↔ Y i a

theorem unpack_before {X Y : Starts (Bundle c)} {k : Int}
    (h : AgreeBefore X Y k) :
    AgreeBefore (unpack c X) (unpack c Y) k := by
  intro i hi a
  have l := c.edge.pos
  simp only [unpack,h i hi,h (i-c.edge.len) (by omega)]

theorem pack_before {X Y : Words A} {k : Int} {a : Letter A}
    (p : Tiled (lab A) X) (cut : X k a) (h : AgreeBefore X Y k)
    (boundary : X (k-c.edge.len) c → ∀ b : Letter A, X k b ↔ Y k b) :
    AgreeBefore (pack c X) (pack c Y) k := by
  intro i hi b
  have l := c.edge.pos
  cases b with
  | single y _ =>
    simp only [pack,h i hi,h (i-c.edge.len) (by omega)]
  | pair y _ =>
    change (X i c ∧ X (i+c.edge.len) y) ↔ (Y i c ∧ Y (i+c.edge.len) y)
    by_cases q : X i c
    · have eq := (h i hi c).mp q
      simp only [q,eq,true_and]
      have h' := Merge.before p q cut hi
      by_cases last : i+c.edge.len=k
      · have tail : i=k-c.edge.len := by omega
        have qc : X (k-c.edge.len) c := by rw [←tail]; exact q
        rw [last]
        exact boundary qc y
      · exact h _ (by change i+c.edge.len≤k at h'; omega) y
    · have z : ¬Y i c := fun z => q ((h i hi c).mpr z)
      simp [q,z]

/-- At an old start-time cut, equality of packed pasts is equivalent
to equality of old pasts and, only if a chosen c ends at the cut,
equality of the single next weighted letter. The letter condition is
simultaneously necessary and sufficient. No slack in the past cutoff. -/
theorem merge_before_iff {X Y : Words A} {k : Int} {a : Letter A}
    (p : Tiled (lab A) X) (q : Tiled (lab A) Y) (cut : X k a) :
    AgreeBefore (pack c X) (pack c Y) k ↔
      AgreeBefore X Y k ∧ (X (k-c.edge.len) c →
        ∀ b : Letter A, X k b ↔ Y k b) := by
  constructor
  · intro h
    have old := unpack_before h
    rw [Merge.left c p,Merge.left c q] at old
    refine ⟨old,?_⟩
    intro bc b
    have lt : k-c.edge.len<k := by have := c.edge.pos; omega
    have by' := (old _ lt _).mp bc
    constructor
    · intro bx
      have j := p.join bc bx (by
        change k-c.edge.len+c.edge.len=k
        omega)
      have t : pack c X (k-c.edge.len) (.pair b j) := by
        change X (k-c.edge.len) c ∧ X (k-c.edge.len+c.edge.len) b
        simpa [bc] using bx
      have t' := (h _ lt _).mp t
      change Y (k-c.edge.len) c ∧ Y (k-c.edge.len+c.edge.len) b at t'
      exact (show k-c.edge.len+c.edge.len=k by omega) ▸ t'.2
    · intro bx
      have j := q.join by' bx (by
        change k-c.edge.len+c.edge.len=k
        omega)
      have t : pack c Y (k-c.edge.len) (.pair b j) := by
        change Y (k-c.edge.len) c ∧ Y (k-c.edge.len+c.edge.len) b
        simpa [by'] using bx
      have t' := (h _ lt _).mpr t
      change X (k-c.edge.len) c ∧ X (k-c.edge.len+c.edge.len) b at t'
      exact (show k-c.edge.len+c.edge.len=k by omega) ▸ t'.2
  · exact fun ⟨h,b⟩ => pack_before p cut h b

/-- The actual reflected pack/unpack, including duration-dependent
reflection. Pair names retain their original unreflected type. -/
def colPack (c : Letter A) := reflect (lab A) (bLab c) (pack c)
def colUnpack (c : Letter A) := reflect (bLab c) (lab A) (unpack c)

theorem col_single (X : Words A) (i : Int) (b : Letter A) (h : b≠c) :
    colPack c X i (.single b h) ↔ X i b ∧ ¬ X (i+b.edge.len) c := by
  unfold colPack reflect rev pack op
  change X (-(-i-b.edge.len)-b.edge.len) b ∧
    ¬X (-(-i-b.edge.len-c.edge.len)-c.edge.len) c ↔ _
  rw [show -(-i-b.edge.len)-b.edge.len=i by omega,
    show -(-i-b.edge.len-c.edge.len)-c.edge.len=i+b.edge.len by omega]

theorem col_pair (X : Words A) (i : Int) (b : Letter A)
    (h : c.edge.dst=b.edge.src) :
    colPack c X i (.pair b h) ↔ X (i+b.edge.len) c ∧ X i b := by
  unfold colPack reflect rev pack op
  change X (-(-i-(bLab c (.pair b h)).len)-c.edge.len) c ∧
    X (-(-i-(bLab c (.pair b h)).len+c.edge.len)-b.edge.len) b ↔ _
  rw [plen]
  rw [show -(-i-(c.edge.len+b.edge.len))-c.edge.len=i+b.edge.len by omega,
      show -(-i-(c.edge.len+b.edge.len)+c.edge.len)-b.edge.len=i by omega]

theorem col_unpack_formula (Y : Starts (Bundle c)) (i : Int) (x : Letter A) :
    colUnpack c Y i x ↔
      (∃ h, Y i (.single x h)) ∨
      (x=c ∧ ∃ y h, Y (i-y.edge.len) (.pair y h)) ∨
      (∃ h, Y i (.pair x h)) := by
  unfold colUnpack reflect rev unpack op
  constructor
  · rintro (⟨h,g⟩|⟨rfl,y,h,g⟩|⟨h,g⟩)
    · refine .inl ⟨h,?_⟩
      change Y (-(-i-x.edge.len)-x.edge.len) (.single x h) at g
      simpa only [show -(-i-x.edge.len)-x.edge.len=i by omega] using g
    · exact .inr (.inl ⟨rfl,y,h,by
        change Y (-(-i-x.edge.len)-((bLab x (.pair y h)).rev).len) (.pair y h) at g
        rw [Edge.rev_len,plen] at g
        simpa only [show -(-i-x.edge.len)-(x.edge.len+y.edge.len)=i-y.edge.len by omega] using g⟩)
    · refine .inr (.inr ⟨h,?_⟩)
      change Y (-(-i-x.edge.len-c.edge.len)-((bLab c (.pair x h)).rev).len) (.pair x h) at g
      rw [Edge.rev_len,plen] at g
      simpa only [show -(-i-x.edge.len-c.edge.len)-(c.edge.len+x.edge.len)=i by omega] using g
  · rintro (⟨h,g⟩|⟨rfl,y,h,g⟩|⟨h,g⟩)
    · refine .inl ⟨h,?_⟩
      change Y (-(-i-x.edge.len)-x.edge.len) (.single x h)
      simpa only [show -(-i-x.edge.len)-x.edge.len=i by omega]
    · refine .inr (.inl ⟨rfl,y,h,?_⟩)
      change Y (-(-i-x.edge.len)-((bLab x (.pair y h)).rev).len) (.pair y h)
      rw [Edge.rev_len,plen,show -(-i-x.edge.len)-(x.edge.len+y.edge.len)=i-y.edge.len by omega]
      exact g
    · refine .inr (.inr ⟨h,?_⟩)
      change Y (-(-i-x.edge.len-c.edge.len)-((bLab c (.pair x h)).rev).len) (.pair x h)
      rw [Edge.rev_len,plen,show -(-i-x.edge.len-c.edge.len)-(c.edge.len+x.edge.len)=i by omega]
      exact g

theorem col_left {X : Words A} (p : Tiled (op (lab A)) X) :
    colUnpack c (colPack c X) = X := by
  unfold colUnpack colPack reflect
  simp only [Function.comp_apply,rev_rev]
  have h := p.reverse
  exact (congrArg (rev (lab A)) (Merge.left c h)).trans (rev_rev (op (lab A)) X)

theorem col_unpack_before {X Y : Starts (Bundle c)} {k : Int}
    (h : AgreeBefore X Y k) :
    AgreeBefore (colUnpack c X) (colUnpack c Y) k := by
  intro i hi a
  rw [col_unpack_formula,col_unpack_formula]
  constructor <;> intro t
  · rcases t with ⟨h',g⟩|⟨rfl,y,h',g⟩|⟨h',g⟩
    · exact .inl ⟨h',(h i hi _).mp g⟩
    · exact .inr (.inl ⟨rfl,y,h',(h _ (by have := y.edge.pos; omega) _).mp g⟩)
    · exact .inr (.inr ⟨h',(h i hi _).mp g⟩)
  · rcases t with ⟨h',g⟩|⟨rfl,y,h',g⟩|⟨h',g⟩
    · exact .inl ⟨h',(h i hi _).mpr g⟩
    · exact .inr (.inl ⟨rfl,y,h',(h _ (by have := y.edge.pos; omega) _).mpr g⟩)
    · exact .inr (.inr ⟨h',(h i hi _).mpr g⟩)

theorem col_pack_before {X Y : Words A} {k : Int} {a : Letter A}
    (p : Tiled (op (lab A)) X) (cut : X k a) (h : AgreeBefore X Y k)
    (boundary : X k c ↔ Y k c) :
    AgreeBefore (colPack c X) (colPack c Y) k := by
  intro i hi b
  have check (y : Letter A) :
      X i y ∧ X (i+y.edge.len) c ↔ Y i y ∧ Y (i+y.edge.len) c := by
    by_cases q : X i y
    · have eq := (h i hi y).mp q
      simp only [q,eq,true_and]
      have h' := Merge.before p q cut hi
      change i+y.edge.len≤k at h'
      by_cases last : i+y.edge.len=k
      · rw [last]; exact boundary
      · exact h _ (by omega) _
    · have z : ¬Y i y := fun z => q ((h i hi y).mpr z)
      simp [q,z]
  cases b with
  | single y n =>
    rw [col_single,col_single]
    by_cases u : X i y
    · have v := (h i hi y).mp u
      have h' := check y
      simp only [u,v,true_and] at h' ⊢
      exact not_congr h'
    · have v : ¬ Y i y := fun v => u ((h i hi y).mpr v)
      simp [u,v]
  | pair y p =>
    rw [col_pair,col_pair]
    exact and_comm.trans ((check y).trans and_comm)

/-- At an old start-time cut in a reflected tiling, there are at most
two possible new pasts, distinguished only by whether c begins at the
cut. The row move may depend on the entire successor letter; the column
move uses this one yes/no branch. -/
theorem col_before_iff {X Y : Words A} {k : Int} {a : Letter A}
    (p : Tiled (op (lab A)) X) (q : Tiled (op (lab A)) Y) (cut : X k a) :
    AgreeBefore (colPack c X) (colPack c Y) k ↔
      AgreeBefore X Y k ∧ (X k c ↔ Y k c) := by
  constructor
  · intro h
    have old := col_unpack_before h
    rw [col_left p,col_left q] at old
    refine ⟨old,?_⟩
    -- Choose the old previous interval, which ends at k.
    obtain ⟨j,b,jb,lo,hi⟩ := p.cover (k-1)
    have lt : j<k := by omega
    have bef := Merge.before p jb cut lt
    have eq : j+b.edge.len=k := by
      change j+b.edge.len≤k at bef
      change k-1<j+b.edge.len at hi
      omega
    have jy := (old j lt _).mp jb
    constructor
    · intro cx
      have ep := p.join jb cx (by change j+b.edge.len=k; exact eq)
      have ep' : c.edge.dst=b.edge.src := ep.symm
      have t : colPack c X j (.pair b ep') := (col_pair _ _ _ _).mpr ⟨by rwa [eq],jb⟩
      have t' := (col_pair _ _ _ _).mp ((h j lt _).mp t)
      simpa only [eq] using t'.1
    · intro cy
      have ep := q.join jy cy (by change j+b.edge.len=k; exact eq)
      have ep' : c.edge.dst=b.edge.src := ep.symm
      have t : colPack c Y j (.pair b ep') := (col_pair _ _ _ _).mpr ⟨by rwa [eq],jy⟩
      have t' := (col_pair _ _ _ _).mp ((h j lt _).mpr t)
      simpa only [eq] using t'.1
  · exact fun ⟨h,b⟩ => col_pack_before p cut h b


open UnitPhase PrivateUnit PlaqueTransport
noncomputable section

variable {α : Type} {E : α → Edge d}

/-- Equality of weighted starts strictly before k is exactly equality
of every physical unit phase strictly before k, even if a tile
straddles the cut. -/
theorem seq_before_iff (x y : Seq E) (k : Int) :
    AgreeBefore (starts x) (starts y) k ↔
      ∀ i : Int, i<k → y.word i=x.word i := by
  constructor
  · intro h i hi
    let p := x.word i
    have j := start_of_phase x i p rfl
    have before : i-(p.offset:Int)<k := by omega
    have j' := (h _ before _).mp j
    have eq := phase_of_start y j' p.offset p.bound
    rw [show i-(p.offset:Int)+p.offset=i by omega] at eq
    exact eq
  · intro h i hi a
    unfold starts
    rw [h i hi]

theorem private_before_iff (V : VertexNames E) (N : Names E)
    (x y : Point (graph V N)) (k : Int) :
    AgreeBefore (starts (toSeq V N x)) (starts (toSeq V N y)) k ↔ Past x k y := by
  rw [seq_before_iff]
  constructor
  · intro h i hi
    have eq := congrArg (unitArrow V N) (h i hi)
    change unitArrow V N (phase V N (y.word i))=unitArrow V N (phase V N (x.word i)) at eq
    simpa only [arrow_phase] using eq
  · intro h i hi
    exact congrArg (phase V N) (h i hi)

/-- Realization of the row predecessor boundary description on actual
unit edge shifts. Encoding starts with Merge.encode simply renames
bundles and therefore does not alter this criterion. -/
theorem row_private_before (c : Letter A) (ne : c.edge.src ≠ c.edge.dst)
    (V : VertexNames (lab A)) (N : Names (lab A))
    (W : VertexNames (bLab c)) (M : Names (bLab c))
    (L K : Nat) (le : ∀ a : Letter A, a.edge.extra≤L)
    (lf : ∀ b : Bundle c, b.edge.extra≤K)
    (x y : Point (graph V N)) (k : Int) (a : Letter A)
    (cut : starts (toSeq V N x) k a) :
    Past (liftPrivate V N W M (Merge.recode c ne) x) k
      (liftPrivate V N W M (Merge.recode c ne) y) ↔
    Past x k y ∧ (starts (toSeq V N x) (k-c.edge.len) c →
       ∀ b, starts (toSeq V N x) k b ↔ starts (toSeq V N y) k b) := by
  rw [←private_before_iff W M,←private_before_iff V N]
  have eq (z : Point (graph V N)) :
      starts (toSeq W M (liftPrivate V N W M (Merge.recode c ne) z)) =
        pack c (starts (toSeq V N z)) :=
    privateIso_starts V N W M (Merge.recode c ne) L K le lf z
  rw [eq,eq]
  exact merge_before_iff (starts_tiled _) (starts_tiled _) cut

/-- The reflected column predecessor boundary description on actual
unit edge shifts, with no arbitrary change of the time origin. -/
theorem col_private_before (c : Letter A) (ne : c.edge.src ≠ c.edge.dst)
    (V : VertexNames (op (lab A))) (N : Names (op (lab A)))
    (W : VertexNames (op (bLab c))) (M : Names (op (bLab c)))
    (L K : Nat) (le : ∀ a : Letter A, a.edge.extra≤L)
    (lf : ∀ b : Bundle c, b.edge.extra≤K)
    (x y : Point (graph V N)) (k : Int) (a : Letter A)
    (cut : starts (toSeq V N x) k a) :
    let f := (Merge.recode c ne).reverse (a:=L+1) (b:=K+1)
      (fun a => by have := le a; change (a.edge.extra:Int)+1≤(L+1:Nat); omega)
      (fun b => by have := lf b; change (b.edge.extra:Int)+1≤(K+1:Nat); omega)
    Past (liftPrivate V N W M f x) k (liftPrivate V N W M f y) ↔
      Past x k y ∧ (starts (toSeq V N x) k c ↔ starts (toSeq V N y) k c) := by
  let f := (Merge.recode c ne).reverse (a:=L+1) (b:=K+1)
      (fun a => by have := le a; change (a.edge.extra:Int)+1≤(L+1:Nat); omega)
      (fun b => by have := lf b; change (b.edge.extra:Int)+1≤(K+1:Nat); omega)
  change Past (liftPrivate V N W M f x) k (liftPrivate V N W M f y) ↔ _
  rw [←private_before_iff W M,←private_before_iff V N]
  have eq (z : Point (graph V N)) :
      starts (toSeq W M (liftPrivate V N W M f z)) =
        colPack c (starts (toSeq V N z)) :=
    privateIso_starts V N W M f L K le lf z
  rw [eq,eq]
  exact col_before_iff (starts_tiled _) (starts_tiled _) cut

end


end SFTDimension.MergeBoundary
