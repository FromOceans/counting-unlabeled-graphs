import GraphCounts.TapePhases

/-! Compile a fixed finite multitape verifier without changing its input
or guessing extra certificate bits. -/
namespace GraphCounts.Many
open Mark.Joint
variable {I A Q : Type}

def inputSides (src : I → Multi.Source A) (i : Sides I) : Multi.Source A :=
  if i.2 then src i.1 else .empty

theorem start_eq {l : ℕ} (src : I → Multi.Source A) (q : Q) (n : ℕ) (w : Fin l → Bool) :
    Multi.start (inputSides src) n w (Phase.ready q) = packed q (inputZ src n w) := by
  unfold Multi.start packed
  congr 1
  funext i
  rcases i with ⟨i,b⟩
  cases b <;> rfl

theorem simulate_input {l : ℕ} (M : Machine I A Q) (src : I → Multi.Source A)
    (q : Q) (n : ℕ) (w : Fin l → Bool) (t : ℕ) :
    ((Multi.advance (stackMachine M))^[3*t]
      (Multi.start (inputSides src) n w (.ready q))).control =
        Phase.ready (((advance M)^[t] (initial M src q n w)).control) := by
  rw [start_eq,simulation,initial_eq]

structure Verifier (I A Q : Type) where
  machine : Machine I A Q
  source : I → Multi.Source A
  start : Q
  length : ℕ → ℕ
  time : ℕ → ℕ
  length_poly : NatPolynomial length
  time_poly : NatPolynomial time
  finishes : ∀ n (w : Fin (length n) → Bool),
    machine.done (((advance machine)^[time n] (initial machine source start n w)).control) = true

namespace Verifier
variable (V : Verifier I A Q)

def wins (n : ℕ) (w : Fin (V.length n) → Bool) :=
  V.machine.accept (((advance V.machine)^[V.time n]
    (initial V.machine V.source V.start n w)).control) = true

noncomputable def count (n : ℕ) := Nat.card {w // V.wins n w}

def simulate : Multi.Verifier (Sides I) A (Phase I A Q) where
  machine := stackMachine V.machine
  source := inputSides V.source
  initial := .ready V.start
  length := V.length
  time := fun n => 3*V.time n
  length_poly := V.length_poly
  time_poly := (NatPolynomial.const 3).mul V.time_poly
  finishes := by
    intro n w
    rw [simulate_input]
    exact V.finishes n w

theorem wins_iff (n : ℕ) (w : Fin (V.length n) → Bool) :
    V.simulate.wins n w ↔ V.wins n w := by
  unfold Multi.Verifier.wins Multi.Verifier.result
  simp only [simulate,simulate_input]
  rfl

theorem count_eq : V.simulate.count = V.count := by
  funext n
  exact Nat.card_congr (Equiv.subtypeEquivRight (V.wins_iff n))

theorem tape_count : V.simulate.tape.witnesses = V.count :=
  V.simulate.count_eq.trans V.count_eq

theorem tape_time (n : ℕ) :
    V.simulate.tape.time n = 3*V.time n*(2*(n+V.length n)+3*V.time n+2) := rfl

end Verifier
end GraphCounts.Many
