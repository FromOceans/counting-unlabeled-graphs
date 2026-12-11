import GraphCounts.ConcreteScheme

/-! A uniform vertex budget for every assignment and every auxiliary group. -/
namespace GraphCounts.Decode.Row.Tables
open Finset Mark.Joint
variable {m K c t : ℕ}

def endpoint (m K : ℕ) := 2*((commonRadius m K+1)*256)^(4*2^K)
def groupBudget (m K : ℕ) := endpoint m K ^ 2 + m^K * endpoint m K ^ K

theorem budget_poly (K : ℕ) : NatPolynomial (fun m => groupBudget m K) := by
  have e : NatPolynomial (fun m => endpoint m K) :=
    (NatPolynomial.const 2).mul ((((common_poly K).add (.const 1)).mul
      (.const 256)).pow (4*2^K))
  exact e.square.add ((NatPolynomial.var.pow K).mul (e.pow K))

theorem cutoff_le (m : ℕ) (i : Fin (c+(K+K))) : cutoff m c K i ≤ endpoint m K := by
  refine Fin.addCases ?_ ?_ i
  · intro a
    rw [cutoff,Fin.addCases_left]
    exact Nat.zero_le _
  · intro a
    rw [cutoff,Fin.addCases_right]
    refine Fin.addCases ?_ ?_ a
    · intro j
      rw [Fin.addCases_left]
      have h := search_spec (common_ge m K) j.val
      exact h.2.1.trans (h.2.2.1.trans (scale_bound _ j.isLt.le))
    · intro j
      rw [Fin.addCases_right]
      exact (search_spec (common_ge m K) j.val).2.2.1.trans (scale_bound _ j.isLt.le)

theorem prefix_le {b M : ℕ} (h : b ≤ M) : (initialPrimes b).val.sum ≤ M^2 := by
  have hs : initialPrimes b ⊆ range M := fun _ hx =>
    mem_range.mpr ((mem_range.mp (mem_filter.mp hx).1).trans_le h)
  rw [sum_val,sq]
  apply (sum_le_card_nsmul _ id M (fun _ hx => (mem_range.mp (hs hx)).le)).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_range M).le)

variable [NeZero m] (T : Tables c t K)

omit [NeZero m] in
theorem code_le (j : Fin t) (x : ℕ → Fin m) :
    code (labelAt (common_ge m K)) (T.schema j) x ≤ endpoint m K ^ K := by
  have h (a) (ha : a ∈ T.schema j) :
      labelAt (common_ge m K) (a,x a) ≤ endpoint m K := by
    have he := (mem_band.mp (label_mem (common_ge m K) a (x a))).2.1
    exact he.le.trans ((search_spec (common_ge m K) a).2.2.1.trans
      (scale_bound _ (mem_range.mp (T.bounded j ha)).le))
  apply (prod_le_prod' h).trans
  rw [prod_const]
  exact Nat.pow_le_pow_right (by unfold endpoint; positivity)
    ((card_le_card (T.bounded j)).trans (card_range K).le)

theorem rows_le (j : Fin t) :
    (rowCodes m K (T.schema j)).val.sum ≤ m^K * endpoint m K ^ K := by
  rw [sum_val]
  apply (sum_le_card_nsmul _ id (endpoint m K ^ K) ?_).trans
  · rw [smul_eq_mul,rowCodes_card]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos m)
      ((card_le_card (T.bounded j)).trans (card_range K).le))
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact T.code_le j _

theorem assignment_le (g : (T.layout m).Assignment) (i : Fin (c+(K+K))) :
    ((T.layout m).encode g i).sum ≤ groupBudget m K := by
  unfold Layout.encode
  split
  · exact (prefix_le (cutoff_le m i)).trans (Nat.le_add_right _ _)
  · next j _ =>
      apply le_trans _ ((T.rows_le (m := m) j).trans (Nat.le_add_left _ _))
      rw [sum_val,sum_val]
      exact sum_le_sum_of_subset (filter_subset _ _)

variable [NeZero K]

theorem count_unbounded
    (extra : (Fin (c+(K+K)) → ℕ) → Target (c+(K+K)) → Bool)
    (v : ↥(menuQueries (fun b : Accepted
      (fun n u => (T.scheme m).check n u && extra n u) (groupBudget m K) => sizes b.val)) → ℕ)
    (hv : ∀ q, v q = a q.val) :
    (T.layout m).countMenu (fun b : Accepted
      (fun n u => (T.scheme m).check n u && extra n u) (groupBudget m K) => sizes b.val)
      (fun b => target b.val) v =
      Nat.card {g : (T.layout m).Assignment // ∃ n u,
        extra n u = true ∧ (T.layout m).Fits n u g} := by
  rw [T.count_tables _ extra v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · rintro ⟨n,u,_,he,hg⟩
    exact ⟨n,u,he,hg⟩
  · rintro ⟨n,u,he,hg⟩
    exact ⟨n,u,fun i => (hg.1 i).2 ▸ T.assignment_le g i,he,hg⟩

def queryBudget (m K c : ℕ) :=
  tupleBound (c+(K+K)) ((c+(K+K))*groupBudget m K) + 1

theorem queryBudget_poly (k a : ℕ) : NatPolynomial (fun x => queryBudget x k a) :=
  ((tupleBound_poly (a+(k+k))).comp
    ((NatPolynomial.const (a+(k+k))).mul (budget_poly k))).add (.const 1)

theorem queries_le (extra : (Fin (c+(K+K)) → ℕ) → Target (c+(K+K)) → Bool) :
    (menuQueries (fun b : Accepted (fun n u => (T.scheme m).check n u && extra n u)
      (groupBudget m K) => sizes b.val)).card ≤ queryBudget m K c :=
  Layout.box_queries _ _

end GraphCounts.Decode.Row.Tables
