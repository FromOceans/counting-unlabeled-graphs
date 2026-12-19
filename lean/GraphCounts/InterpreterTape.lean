import GraphCounts.InterpreterTime

/-! The same finite transducer for all programs and initial stores.
Both input strings start at cell zero, on distinct tracks. -/
namespace GraphCounts.While.VM
open Multi Binary Stack Tableau.Tape

def span (w s : Word) := max w.length s.length

def inputTape (w s : Word) := track (While.raw 0) (span w s) (clean w s)

def device := transducer interpreter (fun _ => none) (.inr .r)

def Completes (w s out : Word) (k : ℕ) :=
  ∃ t ≤ k,
    let z := infiniteRun device.rule device.start (inputTape w s) t
    z.head = 0 ∧ device.halt z.state ∧ ∀ i, device.output (z.tape i) = out[i]?

theorem clean_fits (w s : Word) : Fits (clean w s) (span w s) := by
  intro i
  rcases i with (b|i)
  · cases b <;> simp [clean,bank,span]
  · cases i <;> simp [clean,bank,Row.start,Row.ready,Row.bank,Arith.latch]

theorem interpreter_tape (p : Program) (s : Store) :
    Completes p.pack (storeBits s) (p.eval s)
      (budget (span p.pack (storeBits s)) (time p s+1)) := by
  have h := run_store (machine interpreter (fun _ => false)) (While.raw 0)
    (span p.pack (storeBits s)) ⟨boot interpreter,clean p.pack (storeBits s)⟩
    (time p s+1) (clean_fits _ _)
  refine ⟨_,le_rfl,?_⟩
  dsimp only at h ⊢
  rw [compile _ _ (interpreter_exec p s)] at h
  simp only [device,transducer,inputTape]
  refine ⟨h.1,?_,fun i => h.2.2 i (.inr .r)⟩
  rw [h.2.1]
  rfl

theorem interpreter_cap (p : Program) (s : Store) (r : ℕ)
    (a : p.pack.length ≤ r) (b : (storeBits s).length ≤ r) (c : serialWork p s ≤ r) :
    Completes p.pack (storeBits s) (p.eval s) (195*(r+1)^4) := by
  obtain ⟨t,u,h⟩ := interpreter_tape p s
  refine ⟨t,u.trans ?_,h⟩
  have v : span p.pack (storeBits s) ≤ r := max_le a b
  have w := (time_le p s).trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left c 2))
  unfold budget
  calc
    _ ≤ (13*(r+1)^2)*(15*(r+1)^2) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
    _ = _ := by ring

end GraphCounts.While.VM
