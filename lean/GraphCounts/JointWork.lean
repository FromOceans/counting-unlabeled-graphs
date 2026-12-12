import GraphCounts.RefineBounds

/-! An instrumented implementation materializes each sample vector before
interpolation. The cost counts calls, oracle reads and Newton row operations.
Integer primitives and the work inside each binomial are not bit-charged here. -/
namespace GraphCounts.Mark.Joint
open Finset

def vector {k : ℕ} (f : Fin k → ℕ × ℕ) : Fin k → ℕ × ℕ :=
  let xs := Array.ofFn f
  fun i => xs[i.val]'(by simp [xs])

@[simp] theorem vector_eq {k : ℕ} (f : Fin k → ℕ × ℕ) : vector f = f := by
  funext i
  simp [vector]

def measured (oracle : ℕ → ℕ) :
    List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ × ℕ
  | [], n, c, _, _ =>
    let d := n-c
    let rows := vector (fun i => (oracle (query d i),1))
    (recoverWeight n d (fun i => (rows i).1),1 + Newton.rowOps (2*d) + ∑ i, (rows i).2)
  | d::L, n, c, m, f =>
    let p := Plan.make n c d
    let rows := vector fun i : Fin (p.B+1) =>
      measured oracle L (p.N i) (p.C i) m (shift d c (p.C i) f)
    (refineStep p (fun i => (rows i).1) (c-m d) (d*c-f d),
      1 + Newton.rowOps p.B + ∑ i, (rows i).2)

theorem measured_eq (oracle : ℕ → ℕ) (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (measured oracle L n c m f).1 = solve oracle L n c m f := by
  induction L generalizing n c f with
  | nil => simp [measured,solve]
  | cons d L ih => simp only [measured,solve,vector_eq,ih]

def rowCost (r : ℕ) := 1 + 2*r*(r+1)+r
def work : ℕ → ℕ → ℕ
  | 0,r => rowCost (2*r) + (2*r+1)
  | k+1,r => rowCost (nextSize r) + (nextSize r+1)*work k (nextSize r)

theorem rowCost_poly : NatPolynomial rowCost := by
  have v := NatPolynomial.var
  exact ((NatPolynomial.const 1).add (((NatPolynomial.const 2).mul v).mul
    (v.add (.const 1)))).add v

theorem work_poly (k : ℕ) : NatPolynomial (work k) := by
  induction k with
  | zero =>
    have v := (NatPolynomial.const 2).mul .var
    exact (rowCost_poly.comp v).add (v.add (.const 1))
  | succ k ih =>
    exact (rowCost_poly.comp next_poly).add ((next_poly.add (.const 1)).mul (ih.comp next_poly))

theorem rowCost_le {k r : ℕ} (h : k ≤ r) : 1 + Newton.rowOps k ≤ rowCost r := by
  rw [Newton.rowOps_eq]
  unfold rowCost
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.add_le_add_right h 1)
  omega

theorem work_le (oracle : ℕ → ℕ) {L : List ℕ} {n c r : ℕ} (m f : ℕ → ℕ)
    (hn : n ≤ r) (hc : c ≤ r) (hl : ∀ d ∈ L, d ≤ r) :
    (measured oracle L n c m f).2 ≤ work L.length r := by
  induction L generalizing n c r f with
  | nil =>
    simp only [measured,vector_eq,List.length_nil,work,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    exact Nat.add_le_add (rowCost_le (by omega)) (by omega)
  | cons d L ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    let p := Plan.make n c d
    have fit := fits_make hn hc hd
    simp only [measured,vector_eq,List.length_cons,work]
    apply Nat.add_le_add (rowCost_le fit.B)
    have each (i : Fin (p.B+1)) (_ : i ∈ univ) :
        (measured oracle L (p.N i) (p.C i) m (shift d c (p.C i) f)).2 ≤
          work L.length (nextSize r) := by
      obtain ⟨a,b,e⟩ := next_le hn hc hd i
      exact ih _ a b (fun j hj => (ht j hj).trans e)
    apply (sum_le_sum each).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right fit.B 1)

theorem measured_correct {L : List ℕ} {n c : ℕ} (m f : ℕ → ℕ)
    (hc : c ≤ n) (hn : L.Nodup) (valid : ∀ e ∈ L, 0 < e ∧ m e ≤ c ∧ f e ≤ e*c)
    (oracle : ℕ → ℕ) (answers : ∀ i ∈ queries L n c, oracle i = a i) :
    (measured oracle L n c m f).1 = joint n c L m f :=
  (measured_eq _ _ _ _ _ _).trans (solve_correct m f hc hn valid oracle answers)

theorem joint_bound (n c : ℕ) (L : List ℕ) (m f : ℕ → ℕ) :
    joint n c L m f ≤ 2^(2*(n*n)) := by
  have e : joint n c L m f ≤ A n c := by
    unfold joint refined A
    apply sum_le_sum_of_subset
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  refine (e.trans (A_bound n c)).trans ?_
  rw [two_mul]
  exact mul_bits (fact_bits le_rfl)
    (Nat.pow_le_pow_right (by decide) (choose_bits le_rfl))

end GraphCounts.Mark.Joint
