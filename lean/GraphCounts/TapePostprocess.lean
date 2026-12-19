import GraphCounts.InterpreterTape

/-! Polynomial-time postprocessing on one tape given the generated
program and the true graph prefix. No oracle running time is assumed.
Producing the two input strings is a separate obligation. -/
namespace GraphCounts
open Binary Stack Mark.Joint While.VM

theorem written_length {k : ℕ} (g : WordOracle) (l : List (Fin k)) :
    (writeAnswers g l).1.length ≤ (writeAnswers g l).2 := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [writeAnswers,Flat.payloadInto_eq,List.length_append,payload_length,List.length_map]
    omega

noncomputable def graphStore (k : ℕ) := inputs (fun i : Fin k => a i)

noncomputable def graphBits (k : ℕ) := storeBits (graphStore k)

namespace FiniteDecoder

def Postprocess (D : FiniteDecoder) (f : ℕ → ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ n, let p := D.program n
       let s := graphStore (D.width.eval n)
       p.eval s = (f n).bits ∧ p.pack.length ≤ r n ∧ (storeBits s).length ≤ r n ∧
         serialWork p s ≤ r n

theorem postprocess_tape {D : FiniteDecoder} {f r : ℕ → ℕ} (h : D.Postprocess f r) (n : ℕ) :
    Completes (D.integrated n).1 (graphBits (D.width.eval n)) (f n).bits (195*(r n+1)^4) := by
  obtain ⟨a,b,c,d⟩ := h n
  rw [integrated_bits,← a]
  exact interpreter_cap _ _ _ b c d

end FiniteDecoder

theorem postprocess_counting {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ (D : FiniteDecoder) (r : ℕ → ℕ), NatPolynomial r ∧ D.Postprocess f r := by
  obtain ⟨D,u⟩ := serial_counting h
  obtain ⟨C,d,b⟩ := u (fun _ => 0) (.const 0)
  let g : WordOracle := fun i => ((a i).bits,0)
  have hg : AnswersWithin g (fun _ => 0) := fun _ => ⟨rfl,le_rfl⟩
  refine ⟨D,fun n => C*(n+1)^d,
    (NatPolynomial.const C).mul ((NatPolynomial.var.add (.const 1)).pow d),?_⟩
  intro n
  let k := D.width.eval n
  have e : (serialPrefix g k).1 = storeBits (graphStore k) := by
    rw [(serialPrefix_spec g k).1,prefixWords_eq g (fun _ => rfl)]
    rfl
  have l : (storeBits (graphStore k)).length ≤ (serialPrefix g k).2 := by
    rw [← e]
    exact written_length _ _
  unfold k at e l
  have z := b g hg n
  simp only [FiniteDecoder.serialSolve,FiniteDecoder.integrated_bits,e,process_pack,execute_eq] at z
  dsimp only
  exact ⟨z.1,by omega,by omega,by omega⟩

theorem tape_postprocessing {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ (D : FiniteDecoder) (T : ℕ → ℕ), NatPolynomial T ∧ ∀ n,
      (D.integrated n).1.length ≤ T n ∧ (graphBits (D.width.eval n)).length ≤ T n ∧
      Completes (D.integrated n).1 (graphBits (D.width.eval n)) (f n).bits (T n) := by
  obtain ⟨D,r,hr,b⟩ := postprocess_counting h
  refine ⟨D,fun n => 195*(r n+1)^4,
    (NatPolynomial.const 195).mul ((hr.add (.const 1)).pow 4),fun n => ?_⟩
  have m : r n ≤ 195*(r n+1)^4 := by
    have a : r n+1 ≤ (r n+1)^4 := Nat.le_self_pow (by decide) _
    omega
  rw [D.integrated_bits]
  have t := FiniteDecoder.postprocess_tape b n
  rw [D.integrated_bits] at t
  exact ⟨(b n).2.1.trans m,(b n).2.2.1.trans m,t⟩

end GraphCounts
