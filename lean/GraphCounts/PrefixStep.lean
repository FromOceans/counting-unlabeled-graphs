import GraphCounts.StackCompose
import GraphCounts.WriteOperand

/-! One iteration of a descending query loop. On entry the counter
holds i+1. Prepend the serialized answer to query i and leave i. -/
namespace GraphCounts.While.Prefix
open Multi Binary Stack Call
variable {I : Type}

abbrev Ports (I : Type) := (Call.Port I) ⊕ Reader.Lane
abbrev Program (I : Type) := Code (Ports I) Bool

def state (I : Type) (n : ℕ) (b s : Word) : Stacks (Ports I) Bool :=
  Space.join (frame (unary n) b (blank I)) (Reader.env [] s [] [] [])

def writer (I : Type) : Wiring Reader.Lane (Ports I) where
  pick
    | .buf => .inl (.inl true)
    | i => .inr i
  route
    | .inl (.inl true) => some .buf
    | .inr .buf => none
    | .inr i => some i
    | _ => none
  left i := by cases i <;> rfl
  right j i e := by
    rcases j with ((b|j)|j)
    · cases b <;> cases i <;> first | rfl | cases e
    · cases e
    · cases j <;> cases i <;> first | rfl | cases e

def emit (I : Type) : Program I :=
  (writer I).lift (.seq (.act (Reader.mark false)) Reader.putLoop)

theorem emit_exec (I : Type) (n : ℕ) (x s : Word) :
    Exec (emit I) (state I n x.reverse s) (state I n [] (payload x ++ s)) (4*x.length+3) := by
  have h := Reader.putLoop_exec [] s x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have a := Exec.seq (Reader.mark_exec false [] s x.reverse) h
  rw [show 4*x.length+3 = 1+1+(4*x.length+1) by omega]
  refine (writer I).call a ?_ ?_
  · funext i; cases i <;> rfl
  · funext i; rcases i with ((b|i)|i)
    · cases b <;> rfl
    · rfl
    · cases i <;> rfl

def dec : Act (Ports I) Bool := fun _ i => match i with
  | .inl (.inl false) => .pop
  | _ => .idle

theorem dec_exec (I : Type) (n : ℕ) (s : Word) :
    Exec (.act dec) (state I (n+1) [] s) (state I n [] s) 1 := by
  convert Exec.act dec (state I (n+1) [] s) using 1
  funext i; rcases i with ((b|i)|i)
  · cases b <;> rfl
  · rfl
  · rfl

variable [Fintype I]

def body (p : Code I Bool) (src : I → Option Bool) (o : I) : Program I :=
  .seq (.act dec) (.seq ((Space.left (Call.Port I) Reader.Lane).lift (invoke p src o)) (emit I))

theorem body_exec {p : Code I Bool} {src : I → Option Bool} {o : I}
    {f : ℕ → Word} {T : ℕ → ℕ} (h : Realizes p src o f T) (n : ℕ) (s : Word) :
    Within (body p src o) (state I (n+1) [] s) (state I n [] (payload (f n) ++ s))
      (10*n+7*T n+12) := by
  obtain ⟨k,a,b⟩ := invoke_exec h n
  have v := Space.run_left a (Reader.env [] s [] [] [])
  have l := h.length n
  exact ((dec_exec I n s).within.seq (v.within.seq (emit_exec I n (f n) s).within)).weaken
    (by omega)

end GraphCounts.While.Prefix
