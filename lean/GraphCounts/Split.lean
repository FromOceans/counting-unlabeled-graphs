import GraphCounts.Scales

namespace GraphCounts.Mark
noncomputable section
open Finset Decode

def row (N C d b : ℕ) := ∑ R ∈ rest N C d b, wt (addBack d (C-b) R)
def smallTail (N C d S B H : ℕ) :=
  ∑ b ∈ range (B+1), ∑ j ∈ range (d*B), term N C d S B H b (H+1+j)
def largeTail (N C d S B H : ℕ) :=
  ∑ j ∈ range (C-B), scale C d S B H * row N C d (B+1+j)
def Q (N C d S B h x : ℕ) := binEval (coef N C d S B h) B x

theorem row_sum {N C d S B H b : ℕ} (hb : b ≤ B) :
    scale C d S B H * row N C d b =
      (∑ h ∈ range (H+1), term N C d S B H b h) +
      ∑ j ∈ range (d*B), term N C d S B H b (H+1+j) := by
  rw [← sum_range_add]
  unfold term row
  rw [← mul_sum]
  apply congrArg (scale C d S B H * ·)
  symm
  apply sum_fiberwise_of_maps_to (g := fun R : Shape => loss d R.toList)
  intro R hR
  have hc := (mem_types.mp (mem_filter.mp hR).1).2.2
  unfold loss
  rw [Multiset.length_toList,hc]
  have := Nat.mul_le_mul_left d hb
  exact mem_range.mpr (by omega)

theorem scaled_decomposition {N C d S B H : ℕ} (hd : 0 < d) (hc : B ≤ C)
    (hs : ∀ b ≤ B, sizeAt N C d b ≤ S) :
    scale C d S B H * A N C =
      pack (2^C) (blocks H C (Q N C d S B)) * divisor N C d +
        smallTail N C d S B H + largeTail N C d S B H := by
  have he : A N C = ∑ b ∈ range (C+1), row N C d b := by
    rw [A_types,decompose N C d hd wt]; rfl
  rw [he,show C+1 = B+1+(C-B) by omega,sum_range_add,mul_add,mul_sum,mul_sum]
  apply congrArg (· + largeTail N C d S B H)
  have hr := sum_congr (s₁ := range (B+1)) rfl (fun b hb =>
    row_sum (N := N) (C := C) (d := d) (S := S) (B := B) (H := H)
      (show b ≤ B by have := mem_range.mp hb; omega))
  rw [hr,sum_add_distrib]
  apply congrArg (· + smallTail N C d S B H)
  rw [sum_comm,blocks_sum,sum_mul]
  apply sum_congr rfl
  intro h hh
  unfold Q binEval
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro b hb
  have hle : b ≤ B := by have := mem_range.mp hb; omega
  exact head_term hd hle (hle.trans hc) (hs b hle) (by have := mem_range.mp hh; omega)

end
end GraphCounts.Mark
