import GraphCounts.Expansion

/-! Newton interpolation in the binomial basis at consecutive natural numbers.
The decoder uses only natural arithmetic. The sample hypothesis is finite. -/
namespace GraphCounts
open Finset

/-- Avoid evaluating the branching Pascal recursion in the executable decoder. -/
def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

@[simp] theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  unfold fastChoose
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by omega)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def fastEval (c : ℕ → ℕ) (D n : ℕ) := ∑ i ∈ range (D+1), fastChoose n i * c i

theorem fastEval_eq (c : ℕ → ℕ) (D n : ℕ) : fastEval c D n = binEval c D n := by
  simp [fastEval,binEval]

def delta (f : ℕ → ℕ) (i : ℕ) := f (i+1) - f i

/-- Materialize each row once, avoiding recursive recomputation of differences. -/
def cacheRow (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  let row := Array.ofFn (fun i : Fin m => f i.val)
  fun j => row[j]?.getD 0

theorem cacheRow_eq {m j : ℕ} (f : ℕ → ℕ) (hj : j < m) : cacheRow m f j = f j := by
  unfold cacheRow
  simp only [Array.getElem?_eq_getElem (by simpa using hj :
    j < (Array.ofFn (fun i : Fin m => f i.val)).size),Array.getElem_ofFn,Option.getD_some]

def interpolate (x : ℕ) : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, f => fun _ => f 0
  | D+1, f =>
    -- Sharing the lower coefficients avoids expanding a tree of back substitutions.
    let g := cacheRow (D+1) (interpolate x D (cacheRow (D+1) (delta f)))
    fun i => match i with
      | 0 => f 0 - ∑ j ∈ range (D+1), fastChoose x (j+1) * g j
      | j+1 => g j

theorem bin_split (c : ℕ → ℕ) (D x : ℕ) :
    binEval c (D+1) x = (∑ j ∈ range (D+1), x.choose (j+1) * c (j+1)) + c 0 := by
  unfold binEval
  rw [sum_range_succ']
  simp

theorem bin_step (c : ℕ → ℕ) (D x : ℕ) :
    binEval c (D+1) (x+1) = binEval c (D+1) x + binEval (fun i => c (i+1)) D x := by
  rw [bin_split,bin_split]
  simp only [Nat.choose_succ_succ,add_mul,sum_add_distrib,binEval,Nat.succ_eq_add_one]
  omega

theorem interpolate_correct {x D : ℕ} {f c : ℕ → ℕ}
    (h : ∀ j ≤ D, f j = binEval c D (x+j)) :
    ∀ i ≤ D, interpolate x D f i = c i := by
  induction D generalizing f c with
  | zero =>
    intro i hi
    have hh := h 0 (by omega)
    simp [binEval] at hh
    simpa [interpolate,show i = 0 by omega] using hh
  | succ D ih =>
    have step (j : ℕ) (hj : j ≤ D) :
        cacheRow (D+1) (delta f) j = binEval (fun i => c (i+1)) D (x+j) := by
      rw [cacheRow_eq _ (by omega),delta,h (j+1) (by omega),h j (by omega),← Nat.add_assoc,bin_step,Nat.add_sub_cancel_left]
    have g (j : ℕ) (hj : j ≤ D) :
        cacheRow (D+1) (interpolate x D (cacheRow (D+1) (delta f))) j = c (j+1) := by
      rw [cacheRow_eq _ (by omega)]
      exact ih step j hj
    intro i hi
    cases i with
    | succ i =>
      rw [interpolate]
      exact g i (by omega)
    | zero =>
      have hs : (∑ j ∈ range (D+1), x.choose (j+1) *
          cacheRow (D+1) (interpolate x D (cacheRow (D+1) (delta f))) j) =
          ∑ j ∈ range (D+1), x.choose (j+1) * c (j+1) := by
        apply sum_congr rfl
        intro j hj
        rw [g j (by have := mem_range.mp hj; omega)]
      simp only [interpolate,fastChoose_eq,hs,h 0 (by omega),add_zero,bin_split,Nat.add_sub_cancel_left]

theorem evaluate_samples {x D : ℕ} {f c : ℕ → ℕ}
    (h : ∀ j ≤ D, f j = binEval c D (x+j)) (n : ℕ) :
    binEval (interpolate x D f) D n = binEval c D n := by
  apply sum_congr rfl
  intro i hi
  rw [interpolate_correct h i (by have := mem_range.mp hi; omega)]

end GraphCounts
