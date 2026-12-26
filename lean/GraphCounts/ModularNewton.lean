import GraphCounts.Interpolation

/-! Newton interpolation modulo an arbitrary positive integer. Pascal
differences are unitriangular, so no modular division is required. -/
namespace GraphCounts.BitLayer
open Finset

def minus (m a b : ℕ) := (a+m-b%m)%m

theorem minus_ok {m a b c : ℕ} (hm : 0 < m) (h : a ≡ b+c [MOD m]) :
    minus m a b = c%m := by
  have e : b%m + (a+m-b%m) = a+m := Nat.add_sub_of_le
    ((Nat.mod_lt b hm).le.trans (Nat.le_add_left _ _))
  have t : a+m ≡ a [MOD m] := by simp [Nat.ModEq]
  have r : b%m + (a+m-b%m) ≡ b+c [MOD m] := by rw [e]; exact t.trans h
  exact (Nat.mod_modEq b m).add_left_cancel r

theorem sum_cong {m D : ℕ} {f g : ℕ → ℕ} (h : ∀ j < D, f j ≡ g j [MOD m]) :
    ∑ j ∈ range D, f j ≡ ∑ j ∈ range D, g j [MOD m] := by
  induction D with
  | zero => simp [Nat.ModEq]
  | succ D ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h D (by omega))

def rowOf (m : ℕ) (f : ℕ → ℕ) := Array.ofFn (fun i : Fin m => f i.val)
def atIdx (r : Array ℕ) (i : ℕ) := r[i]?.getD 0

theorem read_row {m j : ℕ} (f : ℕ → ℕ) (hj : j < m) : atIdx (rowOf m f) j = f j :=
  cacheRow_eq f hj

def recover (m x : ℕ) : ℕ → (ℕ → ℕ) → Array ℕ
  | 0, f => rowOf 1 (fun _ => f 0 % m)
  | D+1, f =>
    let row := rowOf (D+1) (fun j => minus m (f (j+1)) (f j))
    let g := recover m x D (atIdx row)
    rowOf (D+2) fun i => match i with
    | 0 => minus m (f 0) (∑ j ∈ range (D+1), Nat.fast_choose x (j+1) * atIdx g j)
    | j+1 => atIdx g j

theorem recover_ok {m x D : ℕ} {f c : ℕ → ℕ} (hm : 0 < m)
    (h : ∀ j ≤ D, f j ≡ binEval c D (x+j) [MOD m]) :
    ∀ i ≤ D, atIdx (recover m x D f) i = c i % m := by
  induction D generalizing f c with
  | zero =>
    intro i hi
    have e := h 0 le_rfl
    rw [recover,read_row _ (by omega)]
    simpa [binEval,Nat.ModEq,show i = 0 by omega] using e
  | succ D ih =>
    let row := atIdx (rowOf (D+1) (fun j => minus m (f (j+1)) (f j)))
    have s (j : ℕ) (hj : j ≤ D) : row j ≡ binEval (fun i => c (i+1)) D (x+j) [MOD m] := by
      have e := h (j+1) (by omega)
      rw [← Nat.add_assoc,bin_step] at e
      have t := e.trans ((h j (by omega)).symm.add (Nat.ModEq.refl _))
      rw [show row j = _ from read_row _ (show j < D+1 by omega),minus_ok hm t]
      exact Nat.mod_modEq _ _
    have g (j : ℕ) (hj : j ≤ D) :
        atIdx (recover m x D row) j = c (j+1)%m := by
      exact ih s j hj
    intro i hi
    rw [recover,read_row _ (by omega)]
    cases i with
    | succ j => exact g j (by omega)
    | zero =>
      have e := h 0 (by omega)
      rw [Nat.add_zero,bin_split] at e
      apply minus_ok hm
      refine e.trans (Nat.ModEq.add ?_ (Nat.ModEq.refl _))
      apply sum_cong
      intro j hj
      rw [← Nat.choose_eq_fast_choose]
      apply Nat.ModEq.mul_left
      rw [g j (by omega)]
      exact (Nat.mod_modEq _ _).symm

end GraphCounts.BitLayer
