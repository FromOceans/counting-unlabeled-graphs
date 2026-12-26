import GraphCounts.PrimeSubstitute

/-! Only exact-weight and overweight assignments are constrained.
Completing a block by ones gives a triangular independence test. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {s b n : ℕ} {S : Finset (Fin s)} {D J : Finset ℕ}
    {f : Fin s → ℕ → ℕ → ℚ} {a : Fin s → ℚ}

def localProd (f : Fin s → ℕ → ℕ → ℚ) (D : Finset ℕ) (L : List ℕ) (j : Fin s) :=
  ∏ i ∈ D, f j i (L.count i)

def sepSum (f : Fin s → ℕ → ℕ → ℚ) (S : Finset (Fin s)) (a : Fin s → ℚ)
    (J : Finset ℕ) (L : List ℕ) := ∑ j ∈ S, a j * localProd f J L j

def BoundaryData (n : ℕ) (f : Fin s → ℕ → ℕ → ℚ) (S : Finset (Fin s))
    (a : Fin s → ℚ) (J : Finset ℕ) :=
  ∀ L : List ℕ, (∀ i ∈ L, i ∈ J) → n ≤ L.sum → (sepSum f S a J L ≠ 0 ↔ L.sum = n)

structure WeightBlock (n b : ℕ) (D : Finset ℕ) where
  row : Fin b → List ℕ
  valid : ∀ j, ∀ i ∈ row j, i ∈ D
  pos : ∀ j, 0 < (row j).sum
  fit : ∀ j, (row j).sum ≤ n
  inc : StrictMono (fun j => (row j).sum)

theorem split_local {X L : List ℕ} (h : D ⊆ J)
    (p : ∀ i ∈ X, i ∈ D) (q : ∀ i ∈ L, i ∈ J \ D)
    (f : Fin s → ℕ → ℕ → ℚ) (j : Fin s) :
    localProd f J (X++L) j = localProd f D X j * localProd f (J \ D) L j := by
  unfold localProd
  rw [← prod_sdiff h,mul_comm]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i hi
    have y : i ∉ L := fun w => (mem_sdiff.mp (q i w)).2 hi
    rw [List.count_append,List.count_eq_zero_of_not_mem y,add_zero]
  · apply prod_congr rfl
    intro i hi
    have y : i ∉ X := fun w => (mem_sdiff.mp hi).2 (p i w)
    rw [List.count_append,List.count_eq_zero_of_not_mem y,zero_add]

theorem sum_blocks (h : D ⊆ J) (B : WeightBlock n b D) {L : List ℕ}
    (q : ∀ i ∈ L, i ∈ J \ D) (c : Fin b → ℚ)
    (f : Fin s → ℕ → ℕ → ℚ) (S : Finset (Fin s)) (a : Fin s → ℚ) :
    ∑ i, c i * sepSum f S a J (B.row i ++ L) =
      ∑ j ∈ S, a j * combineRows (fun i => localProd f D (B.row i)) c j *
        localProd f (J \ D) L j := by
  simp only [sepSum,combineRows,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [split_local h (B.valid i) q]
  ring

theorem staircase (h : D ⊆ J) (one : 1 ∈ J \ D) (B : WeightBlock n b D)
    (v : BoundaryData n f S a J) :
    IndependentOn S (fun i => localProd f D (B.row i)) := by
  intro c y r
  by_contra w
  let T := univ.filter (fun i => c i ≠ 0)
  obtain ⟨k,z,g⟩ := exists_min_image T id ⟨r,mem_filter.mpr ⟨mem_univ _,w⟩⟩
  let L := List.replicate (n-(B.row k).sum) 1
  have q : ∀ i ∈ L, i ∈ J \ D := fun i p => (List.mem_replicate.mp p).2 ▸ one
  have m (i) : ∀ x ∈ B.row i ++ L, x ∈ J :=
    fun x p => (List.mem_append.mp p).elim (fun t => h (B.valid _ _ t))
      (fun t => (mem_sdiff.mp (q _ t)).1)
  have eq : (B.row k ++ L).sum = n := by
    simp only [L,List.sum_append,List.sum_replicate_nat,mul_one,Nat.add_sub_of_le (B.fit k)]
  have f0 : ∑ i, c i * sepSum f S a J (B.row i ++ L) = 0 := by
    rw [sum_blocks h B q]
    exact sum_eq_zero fun j hj => by rw [y j hj,mul_zero,zero_mul]
  rw [sum_eq_single k] at f0
  · exact mul_ne_zero (mem_filter.mp z).2 ((v _ (m k) eq.ge).mpr eq) f0
  · intro i _ ne
    by_cases t : c i = 0
    · rw [t,zero_mul]
    have l : k ≤ i := g i (mem_filter.mpr ⟨mem_univ _,t⟩)
    have e : n < (B.row i ++ L).sum := by
      apply eq.ge.trans_lt
      rw [List.sum_append,List.sum_append]
      exact Nat.add_lt_add_right (B.inc (lt_of_le_of_ne l ne.symm)) _
    have o := not_ne_iff.mp (mt (v _ (m i) e.le).mp e.ne')
    rw [o,mul_zero]
  · simp

end
end GraphCounts.BitLayer.OnePass.Cut
