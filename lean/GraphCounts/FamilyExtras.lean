import GraphCounts.ChargedCells

/-! The list, setup and cell-check charges are uniformly bounded over
every subset of the target rectangle, including the empty subset. -/
namespace GraphCounts.Builder
open Register Arithmetic Mark.Joint Decode Decode.Row Finset
variable {k : ℕ}

theorem extra_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ {r : ℕ} (b : Box k r), extra (sizes b) (target b) ≤ P r := by
  obtain ⟨P,hP,x⟩ := filter_budget k
  obtain ⟨Q,hQ,y⟩ := setup_bound k
  have a := Formula.normalCap_poly k
  have v := (Enumeration.visits_poly k).comp ((NatPolynomial.const k).mul .var)
  refine ⟨_,(v.add (hP.comp a)).add (hQ.comp a),?_⟩
  intro r b
  let R := Formula.normalCap k r
  have e : r ≤ R := Nat.le_add_right _ _
  have s : poolSize k (totalSize (sizes b)) ≤ R :=
    (poly_mono (planSize_poly k) (Layout.box_size b)).trans (Nat.le_add_left _ _)
  have f := x (sizes b) (target b) R s
    (fun i => (Nat.le_of_lt_succ (b.val.2.1 i).isLt).trans e)
    (fun i => (Nat.le_of_lt_succ (b.val.2.2.1 i).isLt).trans e)
    (fun i j => (Nat.le_of_lt_succ (b.val.2.2.2 i j).isLt).trans (Nat.mul_le_mul e e))
  have t := y ⟨sizes b,R,fun i => (Nat.le_of_lt_succ (b.val.1 i).isLt).trans e,
    (Nat.le_add_left _ _).trans s⟩
  exact Nat.add_le_add (Nat.add_le_add ((Enumeration.visits_le _).trans
    (poly_mono (Enumeration.visits_poly k) (Layout.box_size b))) f) t

def retained (test : (Fin k → ℕ) → Target k → Bool) (r : ℕ) :=
  ∑ b : Accepted test r, extra (sizes b.val) (target b.val)

theorem retained_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (test : (Fin k → ℕ) → Target k → Bool) (r : ℕ),
      retained test r ≤ P r := by
  obtain ⟨P,hP,g⟩ := extra_bound k
  refine ⟨_,(box_poly k).mul hP,?_⟩
  intro test r
  apply (sum_le_sum (fun b _ => g b.val)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (accepted_card test r)

end GraphCounts.Builder
