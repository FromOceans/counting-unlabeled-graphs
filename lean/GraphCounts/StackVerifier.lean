import GraphCounts.StackInput

/-! Compile a polynomial-time stack verifier to the unary tape verifier.
The simulation preserves every witness and its length. -/
namespace GraphCounts.Multi
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate Mark.Joint

structure Verifier (I A Q : Type) where
  machine : Machine I A Q
  source : I → Source A
  initial : Q
  length : ℕ → ℕ
  time : ℕ → ℕ
  length_poly : NatPolynomial length
  time_poly : NatPolynomial time
  finishes : ∀ n (w : Fin (length n) → Bool),
    machine.done (((advance machine)^[time n] (start source n w initial)).control) = true

namespace Verifier
variable {I A Q : Type} (V : Verifier I A Q)

def result (n : ℕ) (w : Fin (V.length n) → Bool) :=
  ((advance V.machine)^[V.time n] (start V.source n w V.initial)).control

def wins (n : ℕ) (w : Fin (V.length n) → Bool) :=
  V.machine.accept (V.result n w) = true

noncomputable def count (n : ℕ) := Nat.card {w // V.wins n w}

def duration (n : ℕ) := budget (n+V.length n) (V.time n)

theorem duration_poly : NatPolynomial V.duration :=
  V.time_poly.mul ((((NatPolynomial.const 2).mul (NatPolynomial.var.add V.length_poly)).add
    V.time_poly).add (.const 2))

def tape : UnaryVerifier (Symbol I A) (Mode I A Q) where
  codec := codec V.source
  start := .ready V.initial
  rule := rule V.machine
  halt := halts V.machine
  accept := accepts V.machine
  length := V.length
  time := V.duration
  length_poly := V.length_poly
  time_poly := V.duration_poly
  absorbing := absorbing V.machine
  finishes := by
    intro n w
    refine ⟨budget (max n (V.length n)) (V.time n),?_,?_⟩
    · unfold duration budget
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [run_input]
      exact V.finishes n w

theorem wins_iff (n : ℕ) (w : Fin (V.length n) → Bool) :
    V.wins n w ↔ Unary.Accepts V.tape.rule V.tape.start V.tape.halt V.tape.codec
      n (V.length n) V.tape.accept w := by
  let input := Unary.initial V.tape.codec n (V.length n) w
  let t := budget (max n (V.length n)) (V.time n)
  let y := infiniteRun V.tape.rule V.tape.start input
  have a : (y t).state = Mode.ready (V.result n w) := run_input _ _ _ _ _ _
  have h : V.tape.halt (y t).state := by rw [a]; exact V.finishes n w
  have e : V.tape.accept (y t).state ↔ V.wins n w := by rw [a]; rfl
  constructor
  · intro z
    exact ⟨t,h,e.mpr z⟩
  · rintro ⟨j,d,u⟩
    apply e.mp
    have g {i k : ℕ} (h₀ : V.tape.halt (y i).state) (hk : i ≤ k) : (y k).state = (y i).state :=
      stable_state V.tape.rule V.tape.start input V.tape.halt V.tape.absorbing h₀ hk
    have p : (y t).state = (y j).state := by
      rcases le_total j t with b|b
      · exact g d b
      · exact (g h b).symm
    rw [p]
    exact u

theorem count_eq : V.tape.witnesses = V.count := by
  funext n
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => (V.wins_iff n w).symm))

end Verifier
end GraphCounts.Multi
