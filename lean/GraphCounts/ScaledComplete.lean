import GraphCounts.CountingEquivalence

/-! The number of labelled graph-automorphism pairs is complete for
unary witness counting under polynomial-time truth-table reductions.
The division by each query factorial is performed by the postprocessor. -/
namespace GraphCounts
open While While.Params Binary Mark.Joint

def PrefixReduction (g f : ℕ → ℕ) :=
  ∃ q b : ℕ → ℕ, NatPolynomial q ∧ NatPolynomial b ∧
    TapePoly (fun n => Prefix.packed Call.unary (q n)) ∧
    (∀ n, (While.Params.answerBits g (q n)).length ≤ b n) ∧
    AnswerTape (fun n => While.Params.answerBits g (q n)) (fun n => (f n).bits)

theorem graph_prefix_reduction {f : ℕ → ℕ} (h : UnaryCounting f) : PrefixReduction a f := by
  obtain ⟨q,p,t,b,e⟩ := unary_truth_table h
  exact ⟨q,_,p,p.mul ((NatPolynomial.const 1).add
    ((NatPolynomial.const 2).mul ((p.mul p).add (.const 1)))),t,b,e⟩

noncomputable def pairsCount (n : ℕ) := n.factorial * a n

namespace PairCert

theorem pairs_size (n : ℕ) : (pairsCount n).size ≤ width n + 1 := by
  apply Nat.size_le.mpr
  have h : pairsCount n ≤ 2 ^ width n := by
    rw [pairsCount,← valid_count]
    refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
    simp [Bits]
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem prefix_size (k : ℕ) :
    (While.Params.answerBits pairsCount k).length ≤ k*(1+2*(width k+1)) := by
  change (Prefix.packed (fun i => (pairsCount i).bits) k).length ≤ _
  induction k with
  | zero => simp [Prefix.packed,Stack.storeBits]
  | succ k ih =>
    rw [Prefix.packed_succ,List.length_append,Stack.payload_length,Nat.size_eq_bits_len]
    have u := pairs_size k
    have b : width k ≤ width (k+1) := Decode.Row.poly_mono width_poly (Nat.le_succ k)
    rw [Nat.succ_mul k (1+2*(width (k+1)+1))]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left k (by omega))) (by omega)

noncomputable def stream {q : ℕ → ℕ} (h : NatPolynomial q) : Supply :=
  ⟨fun n => While.Params.answerBits pairsCount (q n),_,h.mul ((NatPolynomial.const 1).add
    ((NatPolynomial.const 2).mul ((width_poly.comp h).add (.const 1)))),fun _ => prefix_size _⟩

theorem read_pairs {q : ℕ → ℕ} (h : NatPolynomial q) :
    (stream h).ctx.Reads (fun n => clipped (q n)) := by
  have e : (stream h).ctx.Reads (fun n => restrictTo pairsCount (q n)) :=
    reads_table pairsCount (argument (stream h).ctx true)
  intro Y D t w i c
  convert (e w c).div c.fact using 1
  funext z
  simp only [clipped,restrictTo,pairsCount]
  split <;> simp [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem reduction {f : ℕ → ℕ} (h : UnaryCounting f) : PrefixReduction pairsCount f := by
  obtain ⟨A,Q,a₀,q₀,V,rfl⟩ := h
  let u := stream V.queries_poly
  exact ⟨V.queries,u.bound,V.queries_poly,u.poly,
    (StackPoly.unary_input.prefix.comp V.queries_poly).tape,u.fits,
    u.tape (V.prefix_reduce u.preserves (read_pairs _))⟩

end PairCert

theorem pairs_complete :
    UnaryCounting pairsCount ∧ ∀ f, UnaryCounting f → PrefixReduction pairsCount f :=
  ⟨PairCert.scaled_counting,fun _ => PairCert.reduction⟩

end GraphCounts
