import GraphCounts.StackArithmetic

/-! A fixed single-tape transducer per operation. The two little-endian
inputs occupy parallel tracks with a common live region. The output
track carries canonical bits, even for noncanonical inputs. -/
namespace GraphCounts.While.Row
open Multi Binary Tableau.Tape

def span (x y : Word) := max x.length y.length

def tapeInput (x y : Word) := track (While.raw 0) (span x y) (start x y)

def tapeSteps (x y : Word) := budget (span x y) (12*(width x y)^2+1)

theorem start_fits (x y : Word) : Fits (start x y) (span x y) := by
  intro i
  cases i <;> simp [start,ready,bank,span,Arith.latch]

def device (op : Arithmetic.Op) := transducer (gate op) (fun _ => none) Slot.out

theorem gate_tape (op : Arithmetic.Op) (x y : Word) :
    let m := device op
    let z := infiniteRun m.rule m.start (tapeInput x y) (tapeSteps x y)
    z.head = 0 ∧ m.halt z.state ∧
      ∀ i, m.output (z.tape i) = (op.eval (value x) (value y)).bits[i]? := by
  have h := run_store (machine (gate op) (fun _ => false)) (While.raw 0) (span x y)
    ⟨boot (gate op),start x y⟩ (12*(width x y)^2+1) (start_fits x y)
  dsimp only at h ⊢
  rw [compile_le _ _ (gate_exec op x y) (time_le op x y)] at h
  simp only [device,transducer,tapeInput,tapeSteps]
  refine ⟨h.1,?_,fun i => h.2.2 i Slot.out⟩
  rw [h.2.1]
  rfl

theorem tapeSteps_le (x y : Word) : tapeSteps x y ≤ 195*(width x y)^4 := by
  have a : 1 ≤ width x y := by unfold width; omega
  have b : span x y + 1 ≤ width x y := by unfold span width; omega
  have c : width x y ≤ (width x y)^2 := by nlinarith
  rw [tapeSteps,budget]
  calc
    _ ≤ (13*(width x y)^2)*(15*(width x y)^2) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

end GraphCounts.While.Row
