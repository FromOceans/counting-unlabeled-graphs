import GraphCounts.InterpreterHeader

/-! A single interpreter independent of the verifier, input length,
program, stored answers and runtime bound. The program is data. -/
namespace GraphCounts.While.VM
open Multi Binary Stack

def body : Prog := .seq (.act pop) decode

def finish : Prog :=
  .seq (.act pop) (.seq (.act pop) (.seq (.act pop)
    (.seq (.act pop) ((io .x).lift Reader.operand))))

def interpreter : Prog := .seq (.loop test body) finish

def result (x s : Word) := bank [] s (Row.start x [])

theorem finish_exec (a : Arg) (s : Store) :
    Exec finish (clean (Program.stop a).pack (storeBits s))
      (result (a.read s) (storeBits s)) (8+Reader.readTime a s) := by
  have h := first_exec a s []
  rw [List.append_nil] at h
  rw [show 8+Reader.readTime a s = 1+1+(1+1+(1+1+(1+1+Reader.readTime a s))) by omega]
  exact Exec.seq (pop_exec false _ _) (Exec.seq (pop_exec false _ _)
    (Exec.seq (pop_exec false _ _) (Exec.seq (pop_exec false _ _) h)))

theorem prepend {s t u : State} {m n : ℕ}
    (yes : test (column s 0) = true) (a : Exec body s t m) (b : Exec interpreter t u n) :
    Exec interpreter s u (1+m+n) := by
  unfold interpreter at *
  cases b with
  | @seq _ _ _ _ _ i j h e =>
    rw [show 1+m+(1+i+j) = 1+(1+m+i)+j by omega]
    exact Exec.seq (Exec.more yes a h) e

def time : Program → Store → ℕ
  | .stop a,s => 10+Reader.readTime a s
  | .push o a b p,s => 12+gateTime o a b s+time p (answer o a b s::s)

def retained : Program → Store → Store
  | .stop _,s => s
  | .push o a b p,s => retained p (answer o a b s::s)

theorem interpreter_exec (p : Program) (s : Store) :
    Exec interpreter (clean p.pack (storeBits s))
      (result (p.eval s) (storeBits (retained p s))) (time p s) := by
  induction p generalizing s with
  | stop a =>
    rw [time,show 10+Reader.readTime a s = 1+1+(8+Reader.readTime a s) by omega]
    exact Exec.seq (Exec.stop (by rfl)) (finish_exec a s)
  | push o a b p ih =>
    have h := Exec.seq (pop_exec true (tag o ++ (a.pack ++ (b.pack ++ p.pack))) (storeBits s))
      (decode_exec o a b s p.pack)
    rw [time,show 12+gateTime o a b s = 1+(1+1+(9+gateTime o a b s)) by omega]
    exact prepend (by rfl) h (ih (answer o a b s::s))

theorem interpreter_steps (p : Program) (s : Store) :
    let z := step^[time p s] ([interpreter],clean p.pack (storeBits s))
    z.1 = [] ∧ z.2 (.inr .r) = (process p.pack (storeBits s)).1 := by
  dsimp only
  rw [(interpreter_exec p s).steps [],process_pack,execute_eq]
  exact ⟨rfl,rfl⟩

end GraphCounts.While.VM
