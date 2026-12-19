import GraphCounts.SweepOutput

/-! Exact output on a standard semi-infinite single tape. The head starts
and ends at zero. The input consists of n copies of one distinguished
symbol followed by blanks. One output track contains the binary answer. -/
namespace GraphCounts
open Tableau.Tape Mark.Joint Binary

structure Transducer (A Q : Type) where
  rule : Rule A Q
  start : Q
  symbol : Bool → A
  distinct : symbol false ≠ symbol true
  output : A → Option Bool
  halt : Q → Prop
  frozen : ∀ q, halt q → ∀ a, rule.state q a = q ∧ rule.write q a = a ∧ rule.move q a = .stay

def TapeTime (f : ℕ → Word) (T : ℕ → ℕ) :=
  ∃ (A Q : Type) (_ : Fintype A) (_ : Fintype Q) (M : Transducer A Q), ∀ n,
    let y := infiniteRun M.rule M.start (fun i => M.symbol (decide (i < n))) (T n)
    y.head = 0 ∧ M.halt y.state ∧ ∀ i, M.output (y.tape i) = (f n)[i]?

def TapePoly (f : ℕ → Word) := ∃ T, NatPolynomial T ∧ TapeTime f T

namespace While
open Multi GridClause.Layout.Joint.Source.Certificate
variable {I : Type}

def unaryData (src : I → Option Bool) (n : ℕ) : Stacks I Bool :=
  fun j => match src j with
  | none => []
  | some a => List.replicate n a

def raw (n i : ℕ) : Track := (decide (i < n),none)

def symbol (src : I → Option Bool) (b : Bool) : Symbol I Bool :=
  ⟨(b,none),b,false,fun j => if b then src j else none⟩

theorem input_eq (src : I → Option Bool) (n : ℕ) :
    (fun i => symbol src (decide (i < n))) = track (raw n) n (unaryData src n) := by
  funext i
  simp only [symbol,track,raw,Symbol.mk.injEq,true_and]
  funext j
  unfold column unaryData
  cases src j <;> by_cases h : i < n <;> simp [h]

theorem unary_fits (src : I → Option Bool) (n : ℕ) : Fits (unaryData src n) n := by
  intro j
  unfold unaryData
  cases src j <;> simp

def transducer (p : Code I Bool) (src : I → Option Bool) (out : I) :
    Transducer (Symbol I Bool) (Mode I Bool (Control p)) where
  rule := rule (machine p (fun _ => false))
  start := .ready (boot p)
  symbol := symbol src
  distinct := by simp [symbol]
  output a := a.col out
  halt := halts (machine p (fun _ => false))
  frozen := by
    intro q h a
    refine ⟨absorbing _ _ h _,?_⟩
    cases q with
    | ready => exact ⟨rfl,rfl⟩
    | down | up => exact False.elim h

def Realizes (p : Code I Bool) (src : I → Option Bool) (out : I)
    (f : ℕ → Word) (T : ℕ → ℕ) :=
  ∀ n, ∃ s k, Exec p (unaryData src n) s k ∧ k ≤ T n ∧ s out = f n

theorem to_tape [Fintype I] {p : Code I Bool} {src : I → Option Bool} {out : I}
    {f : ℕ → Word} {T : ℕ → ℕ} (h : Realizes p src out f T) :
    TapeTime f (fun n => budget n (T n+1)) := by
  classical
  refine ⟨_,_,inferInstance,inferInstance,transducer p src out,?_⟩
  intro n
  obtain ⟨s,k,e,b,w⟩ := h n
  have a := run_store (machine p (fun _ => false)) (raw n) n
    ⟨boot p,unaryData src n⟩ (T n+1) (unary_fits src n)
  dsimp only at a ⊢
  rw [compile_le _ _ e b] at a
  simp only [transducer,input_eq]
  refine ⟨a.1,?_,fun i => ?_⟩
  · rw [a.2.1]
    rfl
  · rw [← w]
    exact a.2.2 i out

theorem polynomial [Fintype I] {p : Code I Bool} {src : I → Option Bool} {out : I}
    {f : ℕ → Word} {T : ℕ → ℕ} (h : Realizes p src out f T) (hp : NatPolynomial T) :
    TapePoly f := by
  have t := hp.add (.const 1)
  exact ⟨_,t.mul ((((NatPolynomial.const 2).mul .var).add t).add (.const 2)),to_tape h⟩

end While
end GraphCounts
