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

/-- Here the order can be quartic while the degree is only linear.
Use a falling factorial with i factors for the i-th binomial. -/
def shortEval (c : ℕ → ℕ) (D n : ℕ) :=
  ∑ i ∈ range (D+1), Nat.fast_choose n i * c i

theorem shortEval_eq (c : ℕ → ℕ) (D n : ℕ) : shortEval c D n = binEval c D n := by
  rw [shortEval,← Nat.choose_eq_fast_choose]
  rfl

def liftRows (D : ℕ) (origin : ℕ → ℕ) (get : ℕ → ℕ → ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | h+1 =>
    let low := atIdx (liftRows D origin get h)
    let sample := rowOf (D+1) (fun j =>
      shortEval low D (origin h+j) % 2^h + 2^h * get h j)
    recover (2^(h+1)) (origin h) D (atIdx sample)

theorem lift_ok {D : ℕ} {origin : ℕ → ℕ} {get : ℕ → ℕ → ℕ} {c : ℕ → ℕ} (H : ℕ)
    (h : ∀ r < H, ∀ j ≤ D, get r j = bit (binEval c D (origin r+j)) r) :
    ∀ i ≤ D, atIdx (liftRows D origin get H) i = c i % 2^H := by
  induction H with
  | zero => simp [liftRows,atIdx,Nat.mod_one]
  | succ r ih =>
    let low := atIdx (liftRows D origin get r)
    have e (n : ℕ) : shortEval low D n ≡ binEval c D n [MOD 2^r] := by
      rw [shortEval_eq]
      apply sum_cong
      intro i hi
      apply Nat.ModEq.mul_left
      dsimp only [low]
      rw [ih (fun s hs => h s (by omega)) i (by omega)]
      exact Nat.mod_modEq _ _
    rw [liftRows]
    apply recover_ok (Nat.two_pow_pos _)
    intro j hj
    rw [read_row _ (by omega),h r (by omega) j hj]
    change shortEval low D (origin r+j) % 2^r + _ ≡ _ [MOD _]
    rw [show shortEval low D _ % 2^r = _ from e (origin r+j),join_bit]
    exact Nat.mod_modEq _ _

theorem lift_exact {D H : ℕ} {origin : ℕ → ℕ} {get : ℕ → ℕ → ℕ} {c : ℕ → ℕ}
    (h : ∀ r < H, ∀ j ≤ D, get r j = bit (binEval c D (origin r+j)) r)
    (b : ∀ i ≤ D, c i < 2^H) (i : ℕ) (hi : i ≤ D) :
    atIdx (liftRows D origin get H) i = c i := by
  rw [lift_ok H h _ hi,Nat.mod_eq_of_lt (b _ hi)]

end GraphCounts.BitLayer
