import GraphCounts.ModularNewton

/-! Lift the entire coefficient vector one bit at a time. Each stage
may use a new origin. All stage origins are fixed before the first read. -/
namespace GraphCounts.BitLayer
open Finset

def bit (u h : ℕ) := (u / 2^h) % 2

theorem join_bit (u h : ℕ) :
    u % 2^h + 2^h * bit u h = u % 2^(h+1) := by
  have e := Nat.mod_add_div (u % (2^h*2)) (2^h)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
  rw [pow_succ]
  exact e

def liftRows (D : ℕ) (origin : ℕ → ℕ) (get : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | h+1 =>
    let low := cacheRow (D+1) (liftRows D origin get h)
    let sample := cacheRow (D+1) (fun j =>
      fastEval low D (origin h+j) % 2^h + 2^h * get h j)
    recover (2^(h+1)) (origin h) D sample

theorem lift_ok {D : ℕ} {origin : ℕ → ℕ} {get : ℕ → ℕ → ℕ} {c : ℕ → ℕ} (H : ℕ)
    (h : ∀ r < H, ∀ j ≤ D, get r j = bit (binEval c D (origin r+j)) r) :
    ∀ i ≤ D, liftRows D origin get H i = c i % 2^H := by
  induction H with
  | zero => simp [liftRows,Nat.mod_one]
  | succ r ih =>
    let low := cacheRow (D+1) (liftRows D origin get r)
    have e (n : ℕ) : fastEval low D n ≡ binEval c D n [MOD 2^r] := by
      rw [fastEval_eq]
      apply sum_cong
      intro i hi
      apply Nat.ModEq.mul_left
      dsimp only [low]
      rw [cacheRow_eq _ hi,ih (fun s hs => h s (by omega)) i (by omega)]
      exact Nat.mod_modEq _ _
    rw [liftRows]
    apply recover_ok (Nat.two_pow_pos _)
    intro j hj
    rw [cacheRow_eq _ (by omega),h r (by omega) j hj]
    change fastEval low D (origin r+j) % 2^r + _ ≡ _ [MOD _]
    rw [show fastEval low D _ % 2^r = _ from e (origin r+j),join_bit]
    exact Nat.mod_modEq _ _

theorem lift_exact {D H : ℕ} {origin : ℕ → ℕ} {get : ℕ → ℕ → ℕ} {c : ℕ → ℕ}
    (h : ∀ r < H, ∀ j ≤ D, get r j = bit (binEval c D (origin r+j)) r)
    (b : ∀ i ≤ D, c i < 2^H) (i : ℕ) (hi : i ≤ D) :
    liftRows D origin get H i = c i := by
  rw [lift_ok H h _ hi,Nat.mod_eq_of_lt (b _ hi)]

end GraphCounts.BitLayer
