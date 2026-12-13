import GraphCounts.WordOracle

/-! Uniformity in the oracle and its charge bound. This is a theorem
about explicit counters, without a machine simulation assumption. -/
namespace GraphCounts
open UnaryVerifier Mark.Joint Binary

def AnswersWithin (g : WordOracle) (p : ℕ → ℕ) :=
  ∀ i, (g i).1 = (a i).bits ∧ (g i).2 ≤ p i

set_option maxHeartbeats 800000 in
theorem unary_counting_words {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        (D.compute g n).1 = (f n).bits ∧ (D.compute g n).2 ≤ C*(n+1)^d := by
  obtain ⟨A,Q,_,_,V,rfl⟩ := h
  obtain ⟨D,P,e,hP,b⟩ := V.builder_profile
  refine ⟨D,?_⟩
  intro p hp
  have q := V.queries_poly
  have r := (q.mul (q.add (hp.comp q))).add V.answerBits_poly
  obtain ⟨C,d,u⟩ := polynomial_envelope (r.add hP)
  refine ⟨C,d,?_⟩
  intro g hg n
  simp only [FiniteDecoder.compute_eq _ _ (fun i => (hg i).1)]
  obtain ⟨t,l⟩ := b n
  refine ⟨t,?_⟩
  have x := V.prefixCost_le (cost := fun i => (g i).2) hp (fun i => (hg i).2) n
  have z := (congrArg (prefixCost (fun i => (g i).2)) (congrFun e n)).le.trans x
  exact (Nat.add_le_add z (show (D.build n).2 + ((D.build n).1.length +
    (D.program n).work (D.feed a n)) ≤ P n by omega)).trans (u n)

def FiniteDecoder.acceptsWord (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :=
  let q := D.compute g n
  (!q.1.isEmpty,q.2+1)

theorem nonempty_bits (n : ℕ) : (!n.bits.isEmpty) = true ↔ 0 < n := by
  by_cases h : n = 0
  · subst n
    simp
  have e : n.bits ≠ [] := by
    intro t
    apply h
    simpa [t,value] using (of_nat n).symm
  simp [e,Nat.pos_of_ne_zero h]

theorem unary_language_words {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ D : FiniteDecoder, ∀ p, NatPolynomial p → ∃ C d : ℕ,
      ∀ g, AnswersWithin g p → ∀ n,
        ((D.acceptsWord g n).1 = true ↔ L n) ∧ (D.acceptsWord g n).2 ≤ C*(n+1)^d := by
  obtain ⟨f,hf,e⟩ := (language_iff L).mp h
  obtain ⟨D,b⟩ := unary_counting_words hf
  refine ⟨D,?_⟩
  intro p hp
  obtain ⟨C,d,w⟩ := b p hp
  refine ⟨C+1,d,?_⟩
  intro g hg n
  obtain ⟨a,z⟩ := w g hg n
  simp only [FiniteDecoder.acceptsWord,a,nonempty_bits,← e,add_mul,one_mul]
  exact ⟨trivial,Nat.add_le_add z (Nat.one_le_pow _ _ (by omega))⟩

end GraphCounts
