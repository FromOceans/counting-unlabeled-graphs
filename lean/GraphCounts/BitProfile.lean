import GraphCounts.BitProgram

/-! Explicit polynomial bounds for the emitted bit string, word operations
and prefix costs. Compiler running time is not included in these measures. -/
namespace GraphCounts.FiniteDecoder
open Register Stack Mark.Joint

def program (D : FiniteDecoder) (n : ℕ) := lower Fin.val () (D.compile n)
def emit (D : FiniteDecoder) (n : ℕ) := (D.program n).pack

def feed (D : FiniteDecoder) (g : ℕ → ℕ) (n : ℕ) :=
  inputs (fun i : Fin (D.width.eval n) => g i.val)

theorem emit_run (D : FiniteDecoder) (g : ℕ → ℕ) (n : ℕ) :
    execute (D.emit n) (D.feed g n) =
      ((D.compile n).out (fun i => g i.val)).bits := by
  rw [emit,execute_eq]
  exact lower_eval () (D.compile n) (initial _)

def bound (k p b : ℕ) :=
  let m := k+p
  (4*m+21)*p + (6+2*m+3*b)

theorem bound_poly {k p b : ℕ → ℕ} (hk : NatPolynomial k)
    (hp : NatPolynomial p) (hb : NatPolynomial b) :
    NatPolynomial (fun n => bound (k n) (p n) (b n)) := by
  have m := hk.add hp
  exact ((((NatPolynomial.const 4).mul m).add (.const 21)).mul hp).add
    (((NatPolynomial.const 6).add ((NatPolynomial.const 2).mul m)).add
      ((NatPolynomial.const 3).mul hb))

theorem program_bound {D : FiniteDecoder} {f P : ℕ → ℕ} (h : D.Profile f P)
    (n b : ℕ) (hb : (f n).size ≤ b) :
    (D.emit n).length ≤ (D.program n).work (D.feed a n) ∧
    (D.program n).work (D.feed a n) ≤ bound (D.width.eval n) (P n) b := by
  constructor
  · rw [emit,program_length]
    exact space_le _ _
  · let p := D.compile n
    let v := D.answers n
    have e : p.out v = f n := (h n).1
    have w : p.costAt v ≤ P n := (h n).2
    have hg := (p.gates_le v).trans w
    have hs : (inputs v).length + p.gates ≤ D.width.eval n + P n := by
      rw [inputs,List.length_ofFn]
      exact Nat.add_le_add le_rfl hg
    apply (lower_work () p (initial v) hs).trans
    exact Nat.add_le_add (Nat.mul_le_mul_left _ w) (Nat.add_le_add_left
      (Nat.mul_le_mul_left 3 (show (p.out v).size ≤ b by rw [e]; exact hb)) _)

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open FiniteDecoder Stack Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem binary_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, execute (D.emit n) (D.feed a n) = (V.witnesses n).bits ∧
        (D.emit n).length ≤ (D.program n).work (D.feed a n) ∧
        (D.program n).work (D.feed a n) ≤ P n := by
  obtain ⟨D,P,e,hP,b⟩ := V.straight_line
  refine ⟨D,_,e,FiniteDecoder.bound_poly D.width.poly hP (V.length_poly.add (.const 1)),?_⟩
  intro n
  refine ⟨?_,program_bound b n _ (Arithmetic.bits (V.witnesses_le n))⟩
  rw [emit_run]
  exact congrArg Nat.bits (b n).1

end GraphCounts.UnaryVerifier

namespace GraphCounts
open Mark.Joint Stack UnaryVerifier

theorem unary_counting_binary {f : ℕ → ℕ} (h : UnaryCounting f)
    {t p : ℕ → ℕ} (hp : NatPolynomial p) (ht : ∀ i, t i ≤ p i) :
    ∃ (D : FiniteDecoder) (C d : ℕ), ∀ n,
      execute (D.emit n) (D.feed a n) = (f n).bits ∧
      prefixCost t (D.width.eval n) + (D.emit n).length +
        (D.program n).work (D.feed a n) ≤ C*(n+1)^d := by
  obtain ⟨A,Q,_,_,V,rfl⟩ := h
  obtain ⟨D,P,he,hP,g⟩ := V.binary_profile
  have q := V.queries_poly
  have r := (q.mul (q.add (hp.comp q))).add V.answerBits_poly
  obtain ⟨C,d,b⟩ := polynomial_envelope ((r.add hP).add hP)
  refine ⟨D,C,d,?_⟩
  intro n
  obtain ⟨e,x,y⟩ := g n
  refine ⟨e,?_⟩
  rw [he]
  exact (Nat.add_le_add (Nat.add_le_add (V.prefixCost_le hp ht n) (x.trans y)) y).trans (b n)

end GraphCounts
