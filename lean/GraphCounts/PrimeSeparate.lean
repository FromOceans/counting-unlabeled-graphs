import GraphCounts.PrimeLift
import GraphCounts.GcdGram

/-! A histogram is determined by its gcd sums even when the tests
are restricted to the union of the supports of two candidates. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode Extremal

variable {L R : List ℕ} {b : ℕ}

theorem gram_separates (l : ∀ x ∈ L, 0 < x ∧ x ≤ b) (r : ∀ x ∈ R, 0 < x ∧ x ≤ b)
    (h : ∀ x, x ∈ L ∨ x ∈ R → F x L = F x R) (i : ℕ) (a : 0 < i) (z : i ≤ b) :
    mult i L = mult i R := by
  have e : G L R + G R L = G L L + G R R := by
    have f : G L R = G L L :=
      congrArg List.sum (List.map_congr_left fun x hx => (h x (.inl hx)).symm)
    have g : G R L = G R R :=
      congrArg List.sum (List.map_congr_left fun x hx => h x (.inr hx))
    rw [f,g]
  rw [← gram_list L R r,← gram_list R L l,← gram_list L L l,← gram_list R R r,
    ← sum_add_distrib,← sum_add_distrib] at e
  have sq (x y : ℕ) : y*x+x*y ≤ x*x+y*y := by
    rcases le_total x y with v|v
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
      nlinarith
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
      nlinarith
  simp only [← mul_add] at e
  have t := (sum_eq_sum_iff_of_le (fun j _ => Nat.mul_le_mul_left j.totient
    (sq (mult j L) (mult j R)))).mp e i (mem_range.mpr (Nat.lt_succ_of_le z))
  have d := Nat.mul_left_cancel (Nat.totient_pos.mpr a) t
  rcases lt_trichotomy (mult i L) (mult i R) with v|v|v
  · nlinarith
  · exact v
  · nlinarith

theorem mult_support (i : ℕ) (U : Finset ℕ) (h : L.toFinset ⊆ U) :
    mult i L = ∑ x ∈ U, L.count x * mark i x := by
  rw [mult,sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply sum_subset h
  intro x _ hx
  simp [List.count_eq_zero_of_not_mem (show x ∉ L by simpa using hx)]

theorem mult_discrepancy (l : ∀ x ∈ L, 0 < x ∧ x ≤ b) (r : ∀ x ∈ R, 0 < x ∧ x ≤ b)
    (v : ¬ L.Perm R) : ∃ i, (i ∈ L ∨ i ∈ R) ∧ mult i L ≠ mult i R := by
  let U := L.toFinset ∪ R.toFinset
  have mem (x : ℕ) : x ∈ U ↔ x ∈ L ∨ x ∈ R := by simp [U]
  have pos (x : ℕ) (hx : x ∈ U) : 0 < x ∧ x ≤ b :=
    (mem x |>.mp hx).elim (l x) (r x)
  have t : (U.filter (fun i => L.count i ≠ R.count i)).Nonempty := by
    rw [List.perm_iff_count] at v
    push_neg at v
    obtain ⟨i,hi⟩ := v
    refine ⟨i,mem_filter.mpr ⟨?_,hi⟩⟩
    rw [mem]
    by_contra! s
    exact hi (by simp [List.count_eq_zero_of_not_mem s.1,List.count_eq_zero_of_not_mem s.2])
  obtain ⟨i,hi,top⟩ := exists_max_image _ id t
  obtain ⟨u,d⟩ := mem_filter.mp hi
  refine ⟨i,(mem i).mp u,?_⟩
  intro e
  rw [mult_support i U subset_union_left,mult_support i U subset_union_right,
    ← add_sum_erase _ _ u,← add_sum_erase _ (fun x => R.count x * mark i x) u] at e
  have a : (∑ x ∈ U.erase i, L.count x * mark i x) =
      ∑ x ∈ U.erase i, R.count x * mark i x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    by_cases k : i ∣ x
    · have y := Nat.le_of_dvd (pos x m).1 k
      have c : L.count x = R.count x := by
        by_contra w
        exact ne (le_antisymm (top _ (mem_filter.mpr ⟨m,w⟩)) y)
      rw [c]
    · simp [mark,k]
  rw [a] at e
  exact d (by simpa [mark] using e)

theorem gcd_separates (l : ∀ x ∈ L, 0 < x ∧ x ≤ b) (r : ∀ x ∈ R, 0 < x ∧ x ≤ b)
    (h : ∀ x, x ∈ L ∨ x ∈ R → F x L = F x R) : L.Perm R := by
  by_contra v
  obtain ⟨i,u,z⟩ := mult_discrepancy l r v
  obtain ⟨a,c⟩ := u.elim (l i) (r i)
  exact z (gram_separates l r h i a c)

end GraphCounts.BitLayer.OnePass.Cut
