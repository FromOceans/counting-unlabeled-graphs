import GraphCounts.SparsePrefix

namespace GraphCounts.BitLayer.Sparse
open Finset

def perLayer (B : ℕ → ℕ) (d : ℕ) :=
  ∑ j ∈ range d, (Excess.heightAt B d (j+1) - Excess.startAt B d (j+1))

def totalBits (B : ℕ → ℕ) (n : ℕ) :=
  ∑ j ∈ range n, perLayer B (j+1)

theorem full_demand (F : Frame) (D : ℕ) :
    F.demand D (F.top D) = ∑ k ∈ range (D+1), (F.hi k - F.lo k) := by
  rw [← Fin.sum_univ_eq_sum_range,Frame.demand]
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (F.le_top _ _ (Nat.le_of_lt_succ i.isLt))]

theorem layer_card (B : ℕ → ℕ) (d : ℕ) : (layer B d).plan.orders.card = perLayer B d := by
  rw [(layer_valid B d).count,full_demand,show 2*d+1 = d+1+d by omega,sum_range_add]
  have e : ∑ i ∈ range (d+1), ((endpoints B d).hi i - (endpoints B d).lo i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have u := mem_range.mp hi
    simp [endpoints,extendColumn,show ¬d < i by omega]
  rw [e,zero_add]
  apply sum_congr rfl
  intro i _
  simp only [endpoints,extendColumn,if_pos (show d < d+1+i by omega),
    show d+1+i-d = i+1 by omega]

theorem exact_total (B : ℕ → ℕ) (n : ℕ) :
    (prefixPlan B n).orders.card = totalBits B n := by
  induction n with
  | zero => simp [prefixPlan,Plan.empty,totalBits]
  | succ n ih =>
    rw [prefixPlan,Plan.join_card (prefix_before B n) (layer_valid B _).fits,ih,layer_card,
      totalBits,totalBits,sum_range_succ]

def value (B r : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else 2^skip d * shortEval ((layer B d).output r) (2*d) n

def recover (B : ℕ → ℕ) (n : ℕ) (r : ℕ → ℕ) :=
  (∑ d ∈ range (n+1), value B r n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem value_ok {B r : ℕ → ℕ} {n d : ℕ}
    (h : ∀ N ∈ (prefixPlan B n).orders, r N = probe B N) (l : d ≤ n) :
    value B r n d = normalized n d := by
  by_cases hd : d = 0
  · subst d
    rw [value,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [value,if_neg hd,shortEval_eq,← Short.eval_eq,binEval,binEval]
  congr 1
  apply sum_congr rfl
  intro i hi
  have u : 1 ≤ d := by omega
  rw [layer_recovered B u (prefix_replies B h d u l) i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem recover_ok {B r : ℕ → ℕ} {n : ℕ}
    (h : ∀ N ∈ (prefixPlan B n).orders, r N = probe B N) :
    recover B n r = a n := by
  have e : (∑ d ∈ range (n+1), value B r n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [value_ok h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [recover,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem sparse_reduction (n : ℕ) :
    let B := Excess.budget
    (prefixPlan B n).orders.card = totalBits B n ∧
    (∀ N ∈ (prefixPlan B n).orders, N < 64*(n+1)^4) ∧
    ∀ r : ℕ → ℕ, (∀ N ∈ (prefixPlan B n).orders, r N = probe B N) → recover B n r = a n :=
  ⟨exact_total _ _,fun _ h => prefix_limit _ h,fun _ h => recover_ok h⟩

end GraphCounts.BitLayer.Sparse
