import GraphCounts.PrimePencilCost

/-! Reserve lengths one and four as separate variables. All remaining
weights except one are still available, since four can be made by two twos. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n : ℕ} {ε : ℚ} {f : Fin n → ℕ → ℕ → ℚ}

def omitFour (j : Fin n) : List ℕ :=
  if rowWeight j = 4 then [2,2] else oneRow j

theorem omit_sum (j : Fin n) : (omitFour j).sum = rowWeight j := by
  unfold omitFour
  split
  next h => rw [h]; rfl
  next => unfold oneRow rowWeight; split <;> simp

theorem omit_ok (j : Fin n) (x : ℕ) (w : x ∈ omitFour j) :
    2 ≤ x ∧ x ≤ n ∧ x ≠ 4 := by
  have := j.isLt
  by_cases h : j.val = 0
  · simp [omitFour,rowWeight,oneRow,h] at w
  by_cases e : j.val+1 = 4
  · simp [omitFour,rowWeight,h,e] at w
    omega
  · simp [omitFour,rowWeight,oneRow,h,e] at w
    omega

def probe (i j : Fin n) (z : ℕ) :=
  List.replicate (n-rowWeight i) 1 ++ List.replicate z 4 ++ omitFour j

theorem probe_sum (i j : Fin n) (z : ℕ) :
    n = (probe i j z).sum ↔ rowWeight i = rowWeight j + z*4 := by
  have w : rowWeight i ≤ n := by have := i.isLt; unfold rowWeight; split <;> omega
  simp only [probe,List.sum_append,List.sum_replicate_nat,mul_one,omit_sum]
  omega

theorem probe_menu (v : 4 ≤ n) (i j : Fin n) (z : ℕ) : OnMenu n (probe i j z) := by
  intro x h
  simp only [probe,List.mem_append,List.mem_replicate] at h
  rcases h with (a|b)|c
  · omega
  · omega
  · have := omit_ok j x c; omega

def leftTable (f : Fin n → ℕ → ℕ → ℚ) : SquareQ n :=
  Matrix.of fun i r => f r 1 (n-rowWeight i)

def rightTable (f : Fin n → ℕ → ℕ → ℚ) : SquareQ n :=
  Matrix.of fun r j => localProd f (((Icc 1 n).erase 1).erase 4) (omitFour j) r

def fourSlice (f : Fin n → ℕ → ℕ → ℚ) (z : ℕ) : SquareQ n :=
  Matrix.of fun i j => productValue f n (probe i j z)

theorem probe_factor (v : 4 ≤ n) (f : Fin n → ℕ → ℕ → ℚ) (i r j : Fin n) (z : ℕ) :
    localProd f (Icc 1 n) (probe i j z) r =
      leftTable f i r * f r 4 z * rightTable f r j := by
  have p : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have q : 4 ∈ (Icc 1 n).erase 1 := mem_erase.mpr ⟨by decide,mem_Icc.mpr ⟨by decide,v⟩⟩
  have a : 1 ∉ omitFour j := fun w => by have := omit_ok j 1 w; omega
  have b : 4 ∉ omitFour j := fun w => (omit_ok j 4 w).2.2 rfl
  have c : (probe i j z).count 1 = n-rowWeight i := by
    simp [probe,List.count_replicate,List.count_eq_zero_of_not_mem a]
  have d : (probe i j z).count 4 = z := by
    simp [probe,List.count_replicate,List.count_eq_zero_of_not_mem b]
  unfold localProd
  rw [← mul_prod_erase _ _ p,← mul_prod_erase _ _ q,c,d,← mul_assoc]
  apply congrArg (fun t => f r 1 (n-rowWeight i)*f r 4 z*t)
  apply prod_congr rfl
  intro k hk
  obtain ⟨m,l⟩ := mem_erase.mp hk
  have u := (mem_erase.mp l).1
  simp [probe,List.count_replicate,Ne.symm m,Ne.symm u]

theorem four_factor (v : 4 ≤ n) (f : Fin n → ℕ → ℕ → ℚ) (z : ℕ) :
    fourSlice f z = leftTable f * Matrix.diagonal (fun r => f r 4 z) * rightTable f := by
  ext i j
  rw [fourSlice,Matrix.of_apply,productValue,Matrix.mul_apply]
  apply sum_congr rfl
  intro r _
  rw [Matrix.mul_diagonal]
  exact probe_factor v f i r j z

theorem four_close (v : 4 ≤ n) (h : TestsWithin n ε f) :
    CloseId (fourSlice f 0) ε ∧ CloseShift (fourSlice f 1) ε := by
  constructor
  · intro i j
    simpa only [fourSlice,Matrix.of_apply,probe_sum,zero_mul,add_zero,row_inj.eq_iff]
      using h _ (probe_menu v i j 0)
  · intro i j
    simpa only [fourSlice,Matrix.of_apply,probe_sum,one_mul,shiftFour]
      using h _ (probe_menu v i j 1)

end
end GraphCounts.BitLayer.OnePass.Cut
