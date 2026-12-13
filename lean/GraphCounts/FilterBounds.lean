import GraphCounts.DirectWork

/-! Uniform bounds before histogram filtering. No realizability assumption is
needed on the cell or the requested matrix. -/
namespace GraphCounts.Decode
open Finset Mark.Joint
variable {k R : ℕ}

theorem readWeights_le (l : List ℕ) (x : ℕ) : ∀ a ∈ readWeights l x, a ≤ x := by
  induction l generalizing x with
  | nil => simp [readWeights]
  | cons w l ih =>
    rw [readWeights,List.forall_mem_cons]
    exact ⟨Nat.div_le_self _ _,fun a ha => (ih _ a ha).trans (Nat.mod_le _ _)⟩

theorem coverage_le (p : ℕ → ℕ) (f : ℕ → ℕ) {c : ℕ} (hc : c ≤ R)
    (hp : ∀ i ∈ range k, p i ≤ R) :
    coverageScore p k c f ≤ k * (R*R) := by
  have each (i) (hi : i ∈ range k) : readMiss (p i) c (f (p i)) ≤ R*R :=
    (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul (hp i hi) hc))
  apply (sum_le_sum each).trans
  rw [sum_const,card_range,smul_eq_mul]

theorem matrix_le (p : ℕ → ℕ) (is : List (Fin k)) (f : ℕ) {c e : ℕ}
    (hc : c ≤ R) (he : e ≤ R*R) :
    ∀ x ∈ readMatrix p is c e f, x ≤ 2*(R*R)+2*R := by
  intro x hx
  exact (readWeights_le _ _ x hx).trans (by omega)

theorem cellWeight_le (n : Fin k → ℕ) (i : Cell k) :
    cellWeight (tagsFor n) i ≤ scaleBound k (totalSize n) := by
  have hb : 2 ≤ planBase n := by unfold planBase; omega
  have w : TagWindow (tagsFor n) k (planBase n) (2*(totalSize n)^2) :=
    primeTag_window hb (by unfold planBase; omega)
  apply (product_bounds w (retained_sub i)).2.trans
  apply le_trans _ (Nat.le_add_right _ 2)
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega : 0 < planBase n)
    (exponent_lt (retained_sub i)).le)

theorem tag_le_scale (n : Fin k → ℕ) (i : ℕ) (hi : i ∈ range k) :
    tagsFor n i ≤ scaleBound k (totalSize n) := by
  apply planMarks_le
  exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.mpr ⟨⟨i,mem_range.mp hi⟩,by simp [indices],rfl⟩))))

theorem cellSums_le {L : List ℕ} {N : ℕ} (i : Index L N) (d : ℕ) :
    sums i d ≤ d*N := by
  unfold sums
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact Nat.zero_le _

end GraphCounts.Decode

namespace GraphCounts.UnaryVerifier
open Decode Decode.Row Mark.Joint Finset
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def filterCap (n : ℕ) :=
  let r := V.mergeCap n
  V.groups*(r*r) + 2*(r*r) + 2*r

theorem filter_poly : NatPolynomial V.filterCap := by
  have r := V.mergeCap_poly
  have p := r.mul r
  exact (((NatPolynomial.const V.groups).mul p).add ((NatPolynomial.const 2).mul p)).add
    ((NatPolynomial.const 2).mul r)

theorem filter_bounds (n : ℕ) (b : V.Targets n) (j : Cycles (sizes b.val))
    (i : HistogramIndex (sizes b.val)) :
    let s := sizes b.val
    let p := tagsFor s
    let r := V.filterCap n
    coverageScore p V.groups j.val (sums i) ≤ r ∧
    (∀ x ∈ readMatrix p (indices V.groups) j.val i.1.val (sums i 2), x ≤ r) ∧
    (∀ a : Cell V.groups, cellWeight p a ≤ r ∧ (target b.val).digit a ≤ r) := by
  intro s p r
  have hm : planSize s ≤ V.mergeCap n :=
    (planSize_le s).trans ((Nat.le_add_right _ _).trans (V.pool_le_cap n b))
  have hs : scaleBound V.groups (totalSize s) ≤ V.mergeCap n :=
    (Nat.le_add_left _ _).trans (V.pool_le_cap n b)
  have hc := (Nat.le_of_lt_succ j.isLt).trans hm
  have he := (Nat.le_of_lt_succ i.1.isLt).trans (Mark.choose_bits hm)
  have hl (d) (hd : d ∈ range V.groups) : p d ≤ V.mergeCap n :=
    (tag_le_scale s d hd).trans hs
  unfold r filterCap
  dsimp only
  refine ⟨(coverage_le p (sums i) hc hl).trans (by omega),?_,?_⟩
  · intro x hx
    exact (matrix_le p (indices V.groups) _ hc he x hx).trans (by omega)
  · intro a
    have z := (cellWeight_le s a).trans hs
    have h : (target b.val).matrix a.val.1 a.val.2 ≤ V.mergeCap n * V.mergeCap n := by
      have g : V.groupCap n ≤ V.mergeCap n := Nat.le_add_right _ _
      exact (Nat.le_of_lt_succ (b.val.val.2.2.2 a.val.1 a.val.2).isLt).trans (Nat.mul_le_mul g g)
    refine ⟨z.trans (by omega),?_⟩
    unfold Target.digit
    split <;> omega

end GraphCounts.UnaryVerifier
