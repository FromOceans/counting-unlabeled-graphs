import GraphCounts.StaticPlan

/-! The decoder receives one natural number and an array of graph counts.
Polynomial lengths are finite expressions, without function-valued parameters. -/
namespace GraphCounts
open Mark.Joint Decode.Row

inductive LengthExpr
  | lit (n : ℕ)
  | input
  | plus (l r : LengthExpr)
  | times (l r : LengthExpr)
  deriving Repr

namespace LengthExpr
def eval : LengthExpr → ℕ → ℕ
  | .lit x, _ => x
  | .input, x => x
  | .plus l r, x => l.eval x + r.eval x
  | .times l r, x => l.eval x * r.eval x

theorem poly (e : LengthExpr) : NatPolynomial e.eval := by
  induction e with
  | lit n => exact .const n
  | input => exact .var
  | plus _ _ l r => exact l.add r
  | times _ _ l r => exact l.mul r

theorem represent {f : ℕ → ℕ} (h : NatPolynomial f) : ∃ e : LengthExpr, e.eval = f := by
  induction h with
  | const n => exact ⟨.lit n,rfl⟩
  | var => exact ⟨.input,rfl⟩
  | add _ _ a b =>
    obtain ⟨l,rfl⟩ := a
    obtain ⟨r,rfl⟩ := b
    exact ⟨.plus l r,rfl⟩
  | mul _ _ a b =>
    obtain ⟨l,rfl⟩ := a
    obtain ⟨r,rfl⟩ := b
    exact ⟨.times l r,rfl⟩

def majorant : LengthExpr → ℕ → ℕ
  | .lit x, _ => x+1
  | .input, x => x+1
  | .plus l r, x => l.majorant x + r.majorant x
  | .times l r, x => l.majorant x * r.majorant x

theorem majorant_poly (e : LengthExpr) : NatPolynomial e.majorant := by
  induction e with
  | lit n => exact .const (n+1)
  | input => exact NatPolynomial.var.add (.const 1)
  | plus _ _ l r => exact l.add r
  | times _ _ l r => exact l.mul r

theorem eval_le (e : LengthExpr) (x : ℕ) : e.eval x + 1 ≤ e.majorant x := by
  induction e with
  | lit n => exact le_rfl
  | input => exact le_rfl
  | plus l r a b => rw [eval,majorant]; omega
  | times l r a b =>
    rw [eval,majorant]
    exact le_trans (by nlinarith : l.eval x*r.eval x + 1 ≤ (l.eval x+1)*(r.eval x+1))
      (Nat.mul_le_mul a b)

end LengthExpr

structure FiniteDecoder where
  c : ℕ
  t : ℕ
  plan : StaticPlan c t 6
  length : LengthExpr
  steps : LengthExpr
  width : LengthExpr

namespace FiniteDecoder
def read (k : ℕ) (v : Array ℕ) (i : ℕ) := if i < k then v[i]?.getD 0 else 0

def run (P : FiniteDecoder) (n : ℕ) (v : Array ℕ) :=
  P.plan.run n (P.length.eval n) (P.steps.eval n) (read (P.width.eval n) v)

def collect (P : FiniteDecoder) (graph : ℕ → ℕ) (n : ℕ) :=
  Array.ofFn fun i : Fin (P.width.eval n) => graph i.val

theorem read_collect (P : FiniteDecoder) (graph : ℕ → ℕ) (n : ℕ) :
    read (P.width.eval n) (P.collect graph n) =
      UnaryVerifier.lookup (fun i : Fin (P.width.eval n) => graph i.val) := by
  funext i
  by_cases hi : i < P.width.eval n
  · simp [read,collect,UnaryVerifier.lookup,hi]
  · simp [read,UnaryVerifier.lookup,hi]

theorem reads_only_prefix (P : FiniteDecoder) (n : ℕ) (v w : Array ℕ)
    (h : ∀ i < P.width.eval n, v[i]? = w[i]?) : P.run n v = P.run n w := by
  unfold run
  apply congrArg (P.plan.run _ _ _)
  funext i
  by_cases hi : i < P.width.eval n
  · simp [read,hi,h i hi]
  · simp [read,hi]

end FiniteDecoder

namespace UnaryVerifier
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem finite_decoder :
    ∃ P : FiniteDecoder, P.width.eval = V.queries ∧
      ∀ (n : ℕ) (v : Array ℕ), (∀ i < P.width.eval n, v[i]? = some (a i)) →
        P.run n v = V.witnesses n := by
  obtain ⟨q,hq⟩ := LengthExpr.represent V.length_poly
  obtain ⟨d,hd⟩ := LengthExpr.represent V.steps_poly
  obtain ⟨w,hw⟩ := LengthExpr.represent V.queries_poly
  let P : FiniteDecoder := ⟨_,_,V.programData,q,d,w⟩
  refine ⟨P,hw,?_⟩
  intro n v hv
  have e : FiniteDecoder.read (P.width.eval n) v =
      lookup (fun i : Fin (V.queries n) => a i.val) := by
    change P.width.eval = V.queries at hw
    rw [hw] at hv ⊢
    funext i
    by_cases h : i < V.queries n
    · simp [FiniteDecoder.read,lookup,h,hv i h]
    · simp [FiniteDecoder.read,lookup,h]
  rw [FiniteDecoder.run,e]
  change V.programData.run n (q.eval n) (d.eval n) _ = _
  rw [hq,hd]
  exact V.program_correct n _ (fun _ => rfl)

end UnaryVerifier
end GraphCounts
