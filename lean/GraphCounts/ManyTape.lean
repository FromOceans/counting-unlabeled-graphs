import GraphCounts.TapeZipper

/-! A fixed family of two-way infinite tapes, with simultaneous reads,
writes and independent head motions. Halted configurations are absorbing. -/
namespace GraphCounts.Many
variable {I A Q : Type}

structure Machine (I A Q : Type) where
  blank : A
  next : Q → (I → A) → Q
  write : Q → (I → A) → I → A
  move : Q → (I → A) → I → Move
  done : Q → Bool
  accept : Q → Bool

structure State (I A Q : Type) where
  control : Q
  tape : I → ℤ → A

def advance (M : Machine I A Q) (x : State I A Q) : State I A Q :=
  let r := fun i => x.tape i 0
  if M.done x.control then x else
    ⟨M.next x.control r,fun i => edit (M.write x.control r i) (M.move x.control r i) (x.tape i)⟩

def unpack (M : Machine I A Q) (q : Q) (z : I → Zipper A) : State I A Q :=
  ⟨q,fun i => view M.blank (z i)⟩

def tops (M : Machine I A Q) (z : I → Zipper A) := fun i => atList M.blank (z i).right 0

def nextZ (M : Machine I A Q) (q : Q) (z : I → Zipper A) :=
  let r := tops M z
  fun i => slide M.blank (M.write q r i) (z i) (M.move q r i)

theorem unpack_step (M : Machine I A Q) (q : Q) (z : I → Zipper A) (h : M.done q = false) :
    advance M (unpack M q z) = unpack M (M.next q (tops M z)) (nextZ M q z) := by
  simp only [advance,unpack,h,Bool.false_eq_true,if_false,nextZ,view_slide]
  rfl

def initial {l : ℕ} (M : Machine I A Q) (src : I → Multi.Source A)
    (q : Q) (n : ℕ) (w : Fin l → Bool) : State I A Q :=
  ⟨q,fun i j => match j with
    | .ofNat k => atList M.blank (Multi.loadSource n w (src i)) k
    | .negSucc _ => M.blank⟩

def inputZ {l : ℕ} (src : I → Multi.Source A) (n : ℕ) (w : Fin l → Bool) :
    I → Zipper A := fun i => ⟨[],Multi.loadSource n w (src i)⟩

theorem initial_eq {l : ℕ} (M : Machine I A Q) (src : I → Multi.Source A)
    (q : Q) (n : ℕ) (w : Fin l → Bool) :
    initial M src q n w = unpack M q (inputZ src n w) := by
  unfold initial unpack
  congr 1

end GraphCounts.Many
