import GraphCounts.RefineCost

/-! Arithmetic work of the numerical kernels of the recursive joint solver.
Plan construction, target shifting, indexing and oracle access are separate. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Finset

def jointRun (oracle : ℕ → ℕ) :
    List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ × ℕ
  | [], n, c, _, _ => weightRun n (n-c) fun i => oracle (query (n-c) i)
  | d::L, n, c, m, f =>
    let p := Mark.Plan.make n c d
    let rows := vector fun i : Fin (p.B+1) =>
      jointRun oracle L (p.N i) (p.C i) m (shift d c (p.C i) f)
    let z := refineRun p (fun i => (rows i).1) (c-m d) (d*c-f d)
    (z.1,z.2 + ∑ i, (rows i).2)

theorem joint_out (oracle : ℕ → ℕ) (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (jointRun oracle L n c m f).1 = solve oracle L n c m f := by
  induction L generalizing n c f with
  | nil => simp only [jointRun,weight_out,solve]
  | cons d L ih => simp only [jointRun,refine_out,vector_eq,ih,solve]

def leafBudget (r : ℕ) := weightBudget (bound 0 r)

theorem leaf_poly : NatPolynomial leafBudget := weight_poly.comp (bound_poly 0)

variable {n c r : ℕ} {m f oracle : ℕ → ℕ}

theorem leaf_cost (hn : n ≤ r) (ok : Call.Valid oracle ⟨[],n,c,m,f⟩) :
    (jointRun oracle [] n c m f).2 ≤ leafBudget r := by
  rw [jointRun]
  apply weight_cost (hn.trans (Call.radius 0 r))
  · have h := query_bound n c (Fin.last _)
    exact h.trans (Nat.add_le_add
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2))
      (Nat.mul_le_mul_left 2 hn))
  · intro j
    apply ok.correct
    rw [queries]
    exact mem_image_of_mem _ (mem_univ j)

theorem joint_budget (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ {L : List ℕ} {n c r : ℕ} {m f oracle : ℕ → ℕ},
      L.length ≤ k → Call.Small r ⟨L,n,c,m,f⟩ → Call.Valid oracle ⟨L,n,c,m,f⟩ →
      (jointRun oracle L n c m f).2 ≤ P r := by
  induction k with
  | zero =>
    refine ⟨_,leaf_poly,?_⟩
    intro L n c r m f oracle hl s ok
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact leaf_cost s.1 ok
  | succ k ih =>
    obtain ⟨P,hP,prev⟩ := ih
    obtain ⟨Q,hQ,step⟩ := refine_budget
    have row := (next_poly.add (.const 1)).mul (hP.comp next_poly)
    refine ⟨_,leaf_poly.add ((hQ.comp next_poly).add row),?_⟩
    intro L n c r m f oracle hl s ok
    cases L with
    | nil => exact (leaf_cost s.1 ok).trans (Nat.le_add_right _ _)
    | cons d L =>
      obtain ⟨hn,hc,hs⟩ := s
      obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hs
      let p := Mark.Plan.make n c d
      have fit := Mark.fits_make hn hc hd
      have good : p.Good := Mark.Plan.good_make (ok.valid d (by simp)).1 ok.cycles
      have h₁ : c-m d ≤ p.B := (Nat.sub_le _ _).trans good.cB
      have h₂ : d*c-f d ≤ nextSize r := (Nat.sub_le _ _).trans fit.H
      have small (i : Fin (p.B+1)) :
          Call.Small (nextSize r) (Call.child d L n c m f i) := by
        obtain ⟨a,b,e⟩ := next_le hn hc hd i
        exact ⟨a,b,fun j hj => (ht j hj).trans e⟩
      have each (i : Fin (p.B+1)) (_ : i ∈ univ) :
          (jointRun oracle L (p.N i) (p.C i) m (shift d c (p.C i) f)).2 ≤ P (nextSize r) :=
        prev (by simp only [List.length_cons] at hl; omega) (small i) (ok.child_valid i)
      simp only [jointRun,vector_eq,joint_out]
      apply le_trans _ (Nat.le_add_left _ _)
      apply Nat.add_le_add (step _ fit h₁ h₂ ?_)
      · apply (sum_le_sum each).trans
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_right fit.B 1)
      · intro i
        have a := (small i).1
        exact (ok.child_valid i).output.trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul a a)))

end GraphCounts.Arithmetic
