import SFTDimension.ResetContext

/-!
A finite-factor token of each marked visit can be stored on either
of its adjacent unit edges. Moving all tokens simultaneously is a
same-time conjugacy of these constrained layers, with inverse delay.
This holds for every marking schedule, including isolated marks,
consecutive marks and infinite gaps.
-/
namespace SFTDimension.MarkerToken

variable {α β : Type}

structure TokenWord (α β : Type) where
  base : ResetContext.Word α
  token : Int → Option β

def AtEnd (w : TokenWord α β) : Prop :=
  ∀ i, (w.token i).isSome = w.base.mark (i+1)

def AtStart (w : TokenWord α β) : Prop :=
  ∀ i, (w.token i).isSome = w.base.mark i

def forward (w : TokenWord α β) : TokenWord α β :=
  ⟨w.base,fun i => w.token (i-1)⟩

def backward (w : TokenWord α β) : TokenWord α β :=
  ⟨w.base,fun i => w.token (i+1)⟩

theorem forward_start {w : TokenWord α β} (h : AtEnd w) :
    AtStart (forward w) := by
  intro i
  change (w.token (i-1)).isSome=w.base.mark i
  rw [h,show i-1+1=i by omega]

theorem backward_end {w : TokenWord α β} (h : AtStart w) :
    AtEnd (backward w) := fun i => h (i+1)

theorem left (w : TokenWord α β) : backward (forward w)=w := by
  cases w with
  | mk b t =>
    unfold backward forward
    congr 1
    funext i
    exact congrArg t (by omega : i+1-1=i)

theorem right (w : TokenWord α β) : forward (backward w)=w := by
  cases w with
  | mk b t =>
    unfold backward forward
    congr 1
    funext i
    exact congrArg t (by omega : i-1+1=i)

def shift (w : TokenWord α β) (n : Int) : TokenWord α β :=
  ⟨⟨fun i => w.base.mark (i+n),fun i => w.base.edge (i+n)⟩,
    fun i => w.token (i+n)⟩

theorem forward_shift (w : TokenWord α β) (n : Int) :
    forward (shift w n) = shift (forward w) n := by
  unfold forward shift
  congr 1
  funext i
  exact congrArg w.token (by omega : i-1+n=i+n-1)

theorem backward_shift (w : TokenWord α β) (n : Int) :
    backward (shift w n) = shift (backward w) n := by
  unfold backward shift
  congr 1
  funext i
  exact congrArg w.token (by omega : i+1+n=i+n+1)

/-- The token map uses one past symbol, preserves the base symbol and
mark at the same time, and imposes no condition on the gaps. -/
theorem forward_local {w v : TokenWord α β} {i j : Int}
    (hm : w.base.mark i=v.base.mark j)
    (he : w.base.edge i=v.base.edge j)
    (ht : w.token (i-1)=v.token (j-1)) :
    (forward w).base.mark i=(forward v).base.mark j ∧
    (forward w).base.edge i=(forward v).base.edge j ∧
    (forward w).token i=(forward v).token j := ⟨hm,he,ht⟩

theorem backward_local {w v : TokenWord α β} {i j : Int}
    (hm : w.base.mark i=v.base.mark j)
    (he : w.base.edge i=v.base.edge j)
    (ht : w.token (i+1)=v.token (j+1)) :
    (backward w).base.mark i=(backward v).base.mark j ∧
    (backward w).base.edge i=(backward v).base.edge j ∧
    (backward w).token i=(backward v).token j := ⟨hm,he,ht⟩

end SFTDimension.MarkerToken
