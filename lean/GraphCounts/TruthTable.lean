import GraphCounts.AnswerTape

/-! Truth-table reduction. The two transducers depend only on the
verifier. The first lists the unary queries in order. The second runs
for a fixed polynomial number of steps on the two input tracks. -/
namespace GraphCounts
open While Binary Mark.Joint

def GraphTruthTable (output : ℕ → Word) :=
  ∃ q : ℕ → ℕ, NatPolynomial q ∧ TapePoly (fun n => Prefix.packed Call.unary (q n)) ∧
    (∀ n, (graphBits (q n)).length ≤ q n*(1+2*(q n*q n+1))) ∧
    AnswerTape (fun n => graphBits (q n)) output

theorem query_length (k : ℕ) : (Prefix.packed Call.unary k).length = k*k := by
  induction k with
  | zero => simp [Prefix.packed,Stack.storeBits]
  | succ k ih =>
    rw [Prefix.packed_succ,List.length_append,ih,Stack.payload_length]
    simp only [Call.unary,List.length_replicate]
    ring

theorem While.Params.to_table {q : ℕ → ℕ} (h : NatPolynomial q) {w : ℕ → Word}
    (a : (supplied h).Easy w) : GraphTruthTable w :=
  ⟨q,h,(StackPoly.unary_input.prefix.comp h).tape,fun _ => bits_bound _,on_answer_tape h a⟩

theorem UnaryVerifier.truth_table {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q) :
    GraphTruthTable (fun n => (V.witnesses n).bits) :=
  While.Params.to_table V.queries_poly V.supplied_reduce

theorem unary_truth_table {f : ℕ → ℕ} (h : UnaryCounting f) :
    GraphTruthTable (fun n => (f n).bits) := by
  obtain ⟨A,Q,a₀,q₀,V,rfl⟩ := h
  exact V.truth_table

theorem many_truth_table {f : ℕ → ℕ} (h : Many.Counting f) :
    GraphTruthTable (fun n => (f n).bits) :=
  unary_truth_table (Many.counting_unary h)

theorem language_truth_table {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ GraphTruthTable (fun n => [b n]) := by
  obtain ⟨f,⟨A,Q,a₀,q₀,V,rfl⟩,e⟩ := (language_iff L).mp h
  refine ⟨fun n => decide (0 < V.witnesses n),fun n => decide_eq_true_iff.trans (e n).symm,?_⟩
  apply While.Params.to_table V.queries_poly
  convert V.supplied_reduce.branch (Params.const _ [true]) (Params.const _ [false]) using 1
  funext n
  split <;> simp_all

end GraphCounts
