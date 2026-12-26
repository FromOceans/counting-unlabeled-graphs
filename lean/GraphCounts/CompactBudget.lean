import GraphCounts.CompactSeparation

/-! The maximum order differs from the information bound by only
O(m^3 log m). The isolation lemma still applies at every address. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle Finset

theorem reserve_le {j m s : ℕ} (b : j < m) (u : pad j < s) :
    2*j*reserve j ≤ 16*s*m^2 := by
  by_cases a : j = 0
  · simp [a]
  have e := step_le (show 1 ≤ j by omega)
  unfold reserve
  apply (Nat.mul_le_mul (show 2*j ≤ 2*m by omega)
    (Nat.mul_le_mul (show 2*pad j+2 ≤ 2*s by omega) (show stride j ≤ 4*m by omega))).trans
  exact le_of_eq (by ring)

theorem cost (m : ℕ) :
    base m ≤ total m + 64*(m+1)^2 + 16*((2*m).size+1)*m^3 := by
  have v : (∑ j ∈ range m, 2*j*reserve j) ≤ ∑ _ ∈ range m, 16*((2*m).size+1)*m^2 := by
    apply sum_le_sum
    intro j hj
    have b := mem_range.mp hj
    apply reserve_le b
    have := Nat.size_le_size (show 2*j ≤ 2*m by omega)
    unfold pad
    omega
  rw [sum_const,card_range,smul_eq_mul] at v
  unfold base
  nlinarith only [v]

theorem base_bound (m : ℕ) : base m ≤ 64*(m+1)^2 + 18*m^4 := by
  have v : (∑ j ∈ range m, 2*j*reserve j) ≤ ∑ _ ∈ range m, 16*m*m^2 := by
    apply sum_le_sum
    intro j hj
    exact reserve_le (mem_range.mp hj) ((pad_le j).trans_lt (mem_range.mp hj))
  rw [sum_const,card_range,smul_eq_mul] at v
  have t := first_hi m
  have z := (comparison m).1.trans (comparison m).2
  unfold firstOrder BitLayer.base at t
  unfold base
  nlinarith only [v,t,z]

theorem upper {d : ℕ} (a : 1 ≤ d) : base (d+1) ≤ 2^(5*(d+1)) := by
  apply (base_bound _).trans
  calc
    _ ≤ 64*(d+1)^4 := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^4)]
    _ ≤ 2^6*(2^d)^4 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left Nat.lt_two_pow_self 4)
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {m : ℕ}

def blockOf (q : Ticket m) := run q.2.1.isLt (valid q)
def address (q : Ticket m) := (blockOf q).order q.2.1 (Triangle.level q)
def position (q : Ticket m) := (blockOf q).height q.2.1 (Triangle.level q)

theorem address_lt (q : Ticket m) : address q < base m :=
  ((runs q.2.1.isLt (valid q)).1.limits (runs q.2.1.isLt (valid q)).2).2.trans_le
    (base_mono.monotone q.1.isLt)

theorem address_inj (m : ℕ) : Function.Injective (address (m := m)) := by
  intro q s e
  obtain ⟨r,a⟩ := runs q.2.1.isLt (valid q)
  obtain ⟨t,b⟩ := runs s.2.1.isLt (valid s)
  have z : blockOf q = blockOf s := r.disjoint t a b e
  have c : (blockOf q).covers s.2.1 (Triangle.level s) := z.symm ▸
    (show (blockOf s).covers s.2.1 (Triangle.level s) from b)
  unfold address at e
  rw [← z] at e
  obtain ⟨i,h⟩ := (blockOf q).distinct a c e
  apply order_inj m
  have d : q.1.val = s.1.val := congrArg Block.d z
  unfold Triangle.order
  rw [h,i,d]

end GraphCounts.BitLayer.Compact
