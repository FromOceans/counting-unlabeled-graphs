import GraphCounts.OneLength

/-! Restricting the residual partition to an arbitrary subset. The proof uses
the complementary subset to bound the rounding error by the unrestricted one. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode
namespace Slice
variable (P : Shape → Bool) {N C d S B H b h : ℕ}

def value (N C d : ℕ) := refined N C (fun m => P (strip d m))
def total (N C d b h : ℕ) := ∑ R ∈ bucket N C d b h, if P R then wt R else 0
def part (N C d b h : ℕ) :=
  ∑ R ∈ bucket N C d b h, if P R then wt (addBack d (C-b) R) else 0
def factor (N C d S B h b : ℕ) :=
  multiplier d S B (sizeAt N C d) h b * total P N C d b h
def poly (N C d S B h x : ℕ) := binEval (factor P N C d S B h) B x
def main (N C d S B H : ℕ) := pack (2^C) (blocks H C (poly P N C d S B))
def comp (m : Shape) := !(P m)

theorem value_split (N C d : ℕ) : value P N C d + value (comp P) N C d = A N C := by
  rw [value,value,refined_types,refined_types,A_types,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  cases he : P (strip d m) <;> simp [comp,he]

theorem total_split (N C d b h : ℕ) :
    total P N C d b h + total (comp P) N C d b h = T N C d b h := by
  rw [total,total,T,← sum_add_distrib]
  apply sum_congr rfl
  intro R _
  cases he : P R <;> simp [comp,he]

theorem poly_split (N C d S B h x : ℕ) :
    poly P N C d S B h x + poly (comp P) N C d S B h x = Q N C d S B h x := by
  unfold poly Q binEval
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [factor,factor,← mul_add,← mul_add,total_split]
  rfl

theorem main_split (N C d S B H : ℕ) :
    main P N C d S B H + main (comp P) N C d S B H =
      pack (2^C) (blocks H C (Q N C d S B)) := by
  unfold main
  rw [blocks_sum,blocks_sum,blocks_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [← mul_add,poly_split]

theorem transport (N C d b h : ℕ) (hd : 0 < d) (hb : b ≤ C) :
    part P N C d b h * den N C d b h = N.factorial * 2^U d C * total P N C d b h := by
  unfold part total
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro R hR
  split
  · obtain ⟨hm,hh⟩ := mem_filter.mp hR
    obtain ⟨hm,hn,hle⟩ := mem_filter.mp hm
    obtain ⟨hp,hs,hc⟩ := mem_types.mp hm
    have he := weight_addBack hd hp hn (C-b)
    rw [addBack_sum,hs,hc,hh,Nat.add_sub_of_le hle,Nat.add_sub_of_le hb] at he
    exact he
  · simp

theorem head (hd : 0 < d) (hb : b ≤ B) (hc : b ≤ C)
    (hs : sizeAt N C d b ≤ S) (hh : h ≤ H) :
    scale C d S B H * part P N C d b h =
      2^((H-h)*C) * (C.choose b * factor P N C d S B h b) * divisor N C d := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (h*C))
  have he : 2^((H-h)*C)*2^(h*C) = 2^(H*C) := by
    rw [← Nat.pow_add,← add_mul,Nat.sub_add_cancel hh]
  rw [scale_transport hd hb hc hs h H _ _ (transport P N C d b h hd hc),← he,factor]
  ring

theorem value_rows (N C d : ℕ) (hd : 0 < d) :
    value P N C d = ∑ b ∈ range (C+1), ∑ R ∈ rest N C d b,
      if P R then wt (addBack d (C-b) R) else 0 := by
  rw [value,refined_types,sum_filter,decompose N C d hd]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro R hR
  rw [strip_addBack (mem_filter.mp hR).2.1]

theorem main_le (hd : 0 < d) (hc : B ≤ C) (hs : ∀ b ≤ B, sizeAt N C d b ≤ S) (H : ℕ) :
    main P N C d S B H * divisor N C d ≤ scale C d S B H * value P N C d := by
  rw [main,blocks_sum,sum_mul,value_rows P N C d hd,mul_sum]
  simp only [poly,binEval,mul_sum,sum_mul]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hc)))
  apply sum_le_sum
  intro b hb
  have ht : b ≤ B := by have := mem_range.mp hb; omega
  have he : (∑ h ∈ range (H+1), 2^((H-h)*C) * (C.choose b * factor P N C d S B h b) *
      divisor N C d) = scale C d S B H * (∑ h ∈ range (H+1), part P N C d b h) := by
    rw [mul_sum]
    exact sum_congr rfl (fun h hh =>
      (head P hd ht (ht.trans hc) (hs b ht) (by have := mem_range.mp hh; omega)).symm)
  rw [he,← mul_sum]
  apply Nat.mul_le_mul_left
  let f := fun R : Shape => if P R then wt (addBack d (C-b) R) else 0
  have hsub : (rest N C d b).filter (fun R => loss d R.toList ∈ range (H+1)) ⊆
      rest N C d b := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset (f := f) hsub)
  rw [← sum_fiberwise_of_maps_to (g := fun R : Shape => loss d R.toList)
    (t := range (H+1)) (fun _ h => (mem_filter.mp h).2) f]
  apply sum_le_sum
  intro h hh
  apply sum_le_sum_of_subset
  intro R hR
  obtain ⟨hm,he⟩ := mem_filter.mp hR
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,by simpa only [he] using hh⟩,he⟩

theorem main_floor {δ t : ℕ} (w : Window N C d S B H δ t) :
    scale C d S B H * value P N C d / divisor N C d = main P N C d S B H := by
  apply Nat.div_eq_of_lt_le (main_le P w.pos w.le w.capacity H)
  have ht := main_le (comp P) w.pos w.le w.capacity H
  have he := scaled_decomposition (H := H) w.pos w.le w.capacity
  rw [← value_split P N C d,← main_split P,mul_add,add_mul] at he
  rw [Nat.succ_mul]
  have := small_tail_bound w
  have := large_tail_bound w
  omega

theorem read {δ t : ℕ} (w : Window N C d S B H δ t) (hh : h ≤ H) :
    readBlock H h C (scale C d S B H * value P N C d) (divisor N C d) =
      poly P N C d S B h C := by
  have hf : ∀ x ∈ blocks H C (poly P N C d S B), x < 2^C := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have he := poly_split P N C d S B (H-i.val) C
    have hh := Q_fits w (H-i.val)
    omega
  rw [readBlock,main_floor P w,main,read_digit (by positivity) _ hf,blocks,
    List.getElem?_ofFn,dif_pos (show H-h < H+1 by omega)]
  simp [Nat.sub_sub_self hh]

theorem diagonal {n c : ℕ} (ha : b ≤ c) (hb : b ≤ C)
    (he : n + d*C = N + d*c) (S B h : ℕ) :
    factor P n c d S B h b = factor P N C d S B h b := by
  have hf := Nat.mul_sub_left_distrib d c b
  have hg := Nat.mul_sub_left_distrib d C b
  have hh := Nat.mul_le_mul_left d ha
  have hi := Nat.mul_le_mul_left d hb
  have hsize : n-d*(c-b) = N-d*(C-b) := by omega
  have hok : d*(c-b) ≤ n ↔ d*(C-b) ≤ N := by omega
  simp only [factor,multiplier,sizeAt,total,bucket,rest,hsize,hok]

end Slice
end
end GraphCounts.Mark
