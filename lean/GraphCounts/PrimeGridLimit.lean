import GraphCounts.PrimeGridSize

/-! A lower bound for every order of the length variables. Extra
lengths above n are permitted, as in the executable traversal. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
variable {n k B a : ℕ} {L : List ℕ}

def gridLoss (k B : ℕ) := k*densityBits k B + (9*k).size + axisBits k B

theorem dyadic_enough (l : 8 ≤ B) (u : gridLoss k B + a ≤ gridBits k B) :
    9 * 2^a * axisSum (dyadicAxes k B) < (vertices (dyadicAxes k B)).card := by
  apply Nat.lt_of_mul_lt_mul_left _ (a := 2^(k*densityBits k B))
  apply lt_of_lt_of_le _ (dyadic_volume k B l)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (dyadic_sum_bound k B)))
  calc
    _ = (9*k)*2^(k*densityBits k B + axisBits k B + a) := by simp only [pow_add]; ring
    _ < 2^(9*k).size*2^(k*densityBits k B + axisBits k B + a) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = 2^(gridLoss k B + a) := by rw [← pow_add]; unfold gridLoss; congr 1; omega

theorem any_order_bound (l : 8 ≤ B) (c : 0 < k)
    (u : gridLoss k B + a ≤ gridBits k B) (v : 2^(1+a+gridBits k B) ≤ n)
    (nd : L.Nodup) (all : ∀ x, 0 < x → x ≤ n → x ∈ L) :
    2^(2^a) ≤ orderRank n L := by
  have g := dyadic_box k B
  have h := dyadic_enough l u
  have w : 2^gridBits k B ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left (gridBits k B) (1+a))).trans v
  have t : 0 < (vertices (dyadicAxes k B)).card := Nat.zero_lt_of_lt h
  obtain ⟨x,hx⟩ := card_pos.mp t
  let i : Fin k := ⟨0,c⟩
  have p : 0 < axisSum (dyadicAxes k B) :=
    lt_of_lt_of_le (card_pos.mpr ⟨x i,Fintype.mem_piFinset.mp hx i⟩)
      (single_le_sum (f := fun j => (dyadicAxes k B j).card)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  have f : 0 < 9 * 2^a * axisSum (dyadicAxes k B) := by positivity
  apply grid_any_order g nd (all 1 Nat.one_pos ((Nat.pow_pos (by decide : 0 < 2)).trans_le w))
    _ (by omega) _ h
  · intro y hy
    apply all _ _ ((g.cap _ hy).trans w)
    unfold labelProd
    exact prod_pos fun j _ => (g.prime j _ (Fintype.mem_piFinset.mp hy j)).pos
  · simpa only [pow_add,pow_one] using v

end GraphCounts.BitLayer.OnePass.Cut
