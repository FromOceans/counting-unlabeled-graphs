import GraphCounts.SerialPrefix

/-! Replacing the linked store by a bit string increases the integrated
charge by at most a quadratic polynomial, even on arbitrary oracle words. -/
namespace GraphCounts
open Stack Mark.Joint

def serialCap (x : ℕ) := 2*x + (4*(2*x)+3)*x

theorem serialCap_poly : NatPolynomial serialCap := by
  have a := (NatPolynomial.const 2).mul .var
  exact a.add ((((NatPolynomial.const 4).mul a).add (.const 3)).mul .var)

theorem serial_cost (p : Program) (s : Store) (x y z : ℕ)
    (h : (storeBits s).length ≤ 2*x) (hy : y ≤ 2*x) :
    y + (z + (p.pack.length + serialWork p s)) ≤
      serialCap (x + (z + (p.pack.length+p.work s))) := by
  let r := x + (z + (p.pack.length+p.work s))
  have a : (storeBits s).length+2*p.work s ≤ 2*r := by unfold r; omega
  have b := serial_bound p s _ a
  have c := b.trans (Nat.mul_le_mul_left _ (show p.work s ≤ r by unfold r; omega))
  unfold serialCap
  unfold r at c
  omega

namespace FiniteDecoder

def serialSolve (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :=
  let b := D.integrated n
  let x := serialPrefix g (D.width.eval n)
  let y := process b.1 x.1
  (y.1,x.2+(b.2+y.2))

theorem integrated_bits (D : FiniteDecoder) (n : ℕ) :
    (D.integrated n).1 = (D.program n).pack := by
  simp only [integrated_eq,build_bits,emit]

theorem serialSolve_spec (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :
    (D.serialSolve g n).1 = (D.solveWords g n).1 ∧
    (D.serialSolve g n).2 ≤ serialCap (D.solveWords g n).2 := by
  obtain ⟨e,h,t⟩ := serialPrefix_spec g (D.width.eval n)
  simp only [serialSolve,solveWords,integrated_bits,e,process_pack,evaluate_pack]
  exact ⟨trivial,serial_cost _ _ _ _ _ h t⟩

def serialDecide (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :=
  let z := D.serialSolve g n
  (!z.1.isEmpty,z.2+1)

end FiniteDecoder

theorem serial_counting {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        (D.serialSolve g n).1 = (f n).bits ∧ (D.serialSolve g n).2 ≤ C*(n+1)^d := by
  obtain ⟨D,b⟩ := integrated_counting h
  refine ⟨D,?_⟩
  intro p hp
  obtain ⟨A,k,t⟩ := b p hp
  have a := (NatPolynomial.const A).mul ((NatPolynomial.var.add (.const 1)).pow k)
  obtain ⟨C,d,u⟩ := polynomial_envelope (serialCap_poly.comp a)
  refine ⟨C,d,?_⟩
  intro g hg n
  obtain ⟨e,w⟩ := D.serialSolve_spec g n
  exact ⟨e.trans (t g hg n).1,(w.trans
    (Decode.Row.poly_mono serialCap_poly (t g hg n).2)).trans (u n)⟩

theorem serial_language {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        ((D.serialDecide g n).1 = true ↔ L n) ∧ (D.serialDecide g n).2 ≤ C*(n+1)^d := by
  obtain ⟨f,hf,e⟩ := (language_iff L).mp h
  obtain ⟨D,b⟩ := serial_counting hf
  refine ⟨D,?_⟩
  intro p hp
  obtain ⟨C,d,w⟩ := b p hp
  refine ⟨C+1,d,?_⟩
  intro g hg n
  obtain ⟨a,z⟩ := w g hg n
  simp only [FiniteDecoder.serialDecide,a,nonempty_bits,← e,add_mul,one_mul]
  exact ⟨trivial,Nat.add_le_add z (Nat.one_le_pow _ _ (by omega))⟩

end GraphCounts
