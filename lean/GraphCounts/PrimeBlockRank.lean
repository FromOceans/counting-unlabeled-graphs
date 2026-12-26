import GraphCounts.PrimeShortPad

/-! General block criterion. Scaling may vary from one letter to
another as long as cross gcds are preserved and the padding contributes
a row term. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

structure BlockData (n : ℕ) (P J : List ℕ) (S : Finset Histogram)
    (L K : Histogram → List ℕ) (f : Histogram → ℕ) : Prop where
  bound : ∀ R ∈ S, bounded n R
  row : ∀ R ∈ S, ∀ i ∈ L R, 0 < i ∧ i ∈ P
  col : ∀ R ∈ S, ∀ i ∈ K R, 0 < i ∧ i ∈ J
  disj : P.Disjoint J
  total : ∀ R ∈ S, (L R).sum + (K R).sum = n
  cross : ∀ R ∈ S, ∀ T ∈ S, G (L R) (K T) = G R.toList T.toList + f R

def blockRow (n : ℕ) (L : Histogram → List ℕ) (f : Histogram → ℕ) (R : Histogram) : ℚ :=
  (n.factorial : ℚ)*2^(energy (L R)+f R) / z (L R)

def blockCol (K : Histogram → List ℕ) (T : Histogram) : ℚ :=
  2^energy (K T) / (z (K T) : ℚ)

variable {n : ℕ} {P J : List ℕ} {S : Finset Histogram}
  {L K : Histogram → List ℕ} {f : Histogram → ℕ}

theorem block_entry (h : BlockData n P J S L K f) {R T : Histogram}
    (r : R ∈ S) (t : T ∈ S) :
    tensor n (L R) (K T) = if (L R).sum = (L T).sum then
      blockRow n L f R * 2^G R.toList T.toList * blockCol K T else 0 := by
  have v := h.total _ t
  have e : (L R ++ K T).sum = n ↔ (L R).sum = (L T).sum := by
    rw [List.sum_append]; omega
  have u : ∀ x ∈ L R, x ∉ K T :=
    fun x hx hy => h.disj (h.row _ r x hx).2 (h.col _ t x hy).2
  simp only [tensor,e]
  split
  · rw [energy_join,h.cross R r T t,z_append u,blockRow,blockCol,Nat.cast_mul]
    simp only [pow_add,div_eq_mul_inv,mul_inv]
    ring
  · rfl

theorem block_rows (h : BlockData n P J S L K f) (c : Histogram → ℚ)
    (e : ∀ T ∈ S, (∑ R ∈ S, c R * tensor n (L R) (K T)) = 0) :
    ∀ U ∈ S, c U = 0 := by
  intro U hu
  let D := S.filter fun R => (L R).sum = (L U).sum
  have lim (R : Histogram) (r : R ∈ D) : bounded n R := by
    exact h.bound R (mem_filter.mp r).1
  have k (T : Histogram) (ht : T ∈ D) :
      (∑ R ∈ D, c R * blockRow n L f R * 2^G R.toList T.toList) = 0 := by
    obtain ⟨t,u⟩ := mem_filter.mp ht
    have v : blockCol K T ≠ 0 := by
      have := z_list_pos _ (fun i hi => (h.col _ t i hi).1)
      unfold blockCol
      positivity
    apply (mul_eq_zero.mp (show (∑ R ∈ D, c R * blockRow n L f R * 2^G R.toList T.toList) *
        blockCol K T = 0 from ?_)).resolve_right v
    rw [← e T t,sum_mul]
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro R r
    rw [block_entry h r t,u]
    split <;> ring
  have z := gram_rows n D lim (fun R => c R * blockRow n L f R) k U (mem_filter.mpr ⟨hu,rfl⟩)
  apply (mul_eq_zero.mp z).resolve_right
  have := z_list_pos _ (fun i hi => (h.row _ hu i hi).1)
  have := Nat.factorial_pos n
  unfold blockRow
  positivity

theorem block_rank (h : BlockData n P J S L K f) : S.card ≤ (flat n P J).rank := by
  classical
  have rows (R : ↥S) : (L R.val : Histogram) ∈ available n P := by
    have v := h.total _ R.property
    apply available_iff.mpr
    rw [Multiset.sum_coe]
    exact ⟨by omega,fun x hx => h.row _ R.property x (Multiset.mem_coe.mp hx)⟩
  have cols (T : ↥S) : (K T.val : Histogram) ∈ available n J := by
    have v := h.total _ T.property
    apply available_iff.mpr
    rw [Multiset.sum_coe]
    exact ⟨by omega,fun x hx => h.col _ T.property x (Multiset.mem_coe.mp hx)⟩
  let l := fun R : ↥S => (⟨_,rows R⟩ : ↥(available n P))
  let j := fun T : ↥S => (⟨_,cols T⟩ : ↥(available n J))
  let M : Matrix ↥S ↥S ℚ := Matrix.of fun R T =>
    tensor n (L R.val) (K T.val)
  have r : (flat n P J).submatrix l j = M := by
    ext R T
    exact as_list n (L R.val) (K T.val)
  have z := rank_restrict (flat n P J) l j
  rw [r] at z
  apply le_trans _ z
  rw [← Fintype.card_coe]
  apply ge_of_eq
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro f e R
  let c : Histogram → ℚ := fun i => if g : i ∈ S then f ⟨i,g⟩ else 0
  have u : ∀ T ∈ S, (∑ i ∈ S, c i * tensor n (L i) (K T)) = 0 := by
    intro T hT
    have v := congrFun e (⟨T,hT⟩ : ↥S)
    rw [← sum_coe_sort]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row_apply,
      M,Matrix.of_apply] at v
    simpa only [c,dif_pos (Subtype.property _)] using v
  have x := block_rows h c u R.val R.property
  simpa [c,R.property] using x

end
end GraphCounts.BitLayer.OnePass.Cut
