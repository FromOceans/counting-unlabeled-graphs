import GraphCounts.BitStore

/-! Charge round trips to the stack head and writes of new payloads.
A single envelope bounds the stored bits throughout execution. -/
namespace GraphCounts.Stack
open Binary Arithmetic

def stopFee (a : Arg) (s : Word) := 4+a.space+2*(load a s).2

def stepFee (o : Op) (a b : Arg) (s : Word) :=
  let x := load a s
  let y := load b s
  4+a.space+b.space+2*x.2+2*y.2+Binary.work o x.1 y.1+
    (1+2*(Binary.run o x.1 y.1).length)

def serialWork : Program → Store → ℕ
  | .stop a,s => stopFee a (storeBits s)
  | .push o a b p,s =>
    stepFee o a b (storeBits s) + serialWork p (Binary.run o (a.read s) (b.read s)::s)

theorem step_bound (o : Op) (a b : Arg) (s : Store) :
    stepFee o a b (storeBits s) ≤ 4*(storeBits s).length+3*toll o a b s := by
  obtain ⟨e,h⟩ := load_spec a s
  obtain ⟨f,g⟩ := load_spec b s
  have x := growth o (a.read s) (b.read s) s
  rw [store_cons] at x
  simp only [stepFee,e,f,toll,Arg.access]
  omega

theorem serial_bound (p : Program) (s : Store) (r : ℕ)
    (h : (storeBits s).length+2*p.work s ≤ r) :
    serialWork p s ≤ (4*r+3)*p.work s := by
  induction p generalizing s with
  | stop a =>
    have x := (load_spec a s).2
    simp only [serialWork,stopFee,Program.work,Arg.access] at h ⊢
    have t : 4*r ≤ 4*r*(4+(a.space+(a.read s).length)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [add_mul]
    omega
  | push o a b p ih =>
    rw [Program.work] at h ⊢
    let z := Binary.run o (a.read s) (b.read s)
    have g : (storeBits (z::s)).length+2*p.work (z::s) ≤ r := by
      have u := growth o (a.read s) (b.read s) s
      unfold z
      unfold toll at h
      omega
    rw [serialWork,mul_add]
    apply Nat.add_le_add _ (ih _ g)
    apply (step_bound _ _ _ _).trans
    rw [add_mul]
    have q : 0 < toll o a b s := by unfold toll; omega
    exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left 4 (by omega : (storeBits s).length ≤ r))
      (Nat.le_mul_of_pos_right _ q)) le_rfl

end GraphCounts.Stack
