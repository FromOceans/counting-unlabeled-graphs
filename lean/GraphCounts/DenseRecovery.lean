import GraphCounts.DenseSelector

/-! Exact recovery, optimality for independent columns and an
eventually full interval of graph orders. This theorem uses the
inverse of a bijection and does not assert an implementation cost. -/
namespace GraphCounts.BitLayer.Compact.Dense
open Finset Triangle

variable {D n : ℕ}

def layer (x : Family (n+1)) (d : ℕ) :=
  if d = 0 then 1 else if h : d < n+1 then
    2^skip d * Taper.evaluate d n (unpack (x ⟨d,h⟩)) else 0

def evaluateTable (x : Family (n+1)) :=
  (∑ d ∈ range (n+1), layer x d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem layer_eq {d : ℕ} (b : d < n+1) :
    layer (graphs (n+1)) d = normalized n d := by
  by_cases e : d = 0
  · subst d
    rw [layer,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [layer,if_neg e,dif_pos b,Triangle.scale (by omega),Taper.evaluate,Taper.evaluate]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [graphs,encode_ok _ _ (mem_range.mp hi)]
  rfl

theorem evaluate_graph (n : ℕ) : evaluateTable (graphs (n+1)) = a n := by
  have e : (∑ d ∈ range (n+1), layer (graphs (n+1)) d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [layer_eq (mem_range.mp hd),scale_normalized,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [evaluateTable,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

noncomputable def decode (p : 2^24 ≤ D) (v : Probe (n+1) → Bool) :=
  evaluateTable (inverse p v)

theorem dense_recovery (p : 2^24 ≤ D) (n : ℕ) :
    decode p (word p (n+1)) = a n := by
  rw [decode,exact_table,evaluate_graph]

/-- The cutoff and the selector are independent of the target order.
The last coordinate is occupied too, once a full layer is present. -/
theorem optimum (p : 2^24 ≤ D) (n : ℕ) :
    decode p (word p (n+1)) = a n ∧
    Function.Injective (addr p (m := n+1)) ∧
    Function.Bijective (observe p (m := n+1)) ∧
    Fintype.card (Probe (n+1)) = total (n+1) ∧
    (∀ k, ∀ f : Family (n+1) → Fin k → Bool, Function.Injective f → total (n+1) ≤ k) ∧
    (∀ q : Probe (n+1), addr p q < total (n+1)+base D) ∧
    (D ≤ n+1 → (∀ q : Probe (n+1), addr p q < total (n+1)+overhead D) ∧
      ∀ N, base D ≤ N → N < total (n+1)+overhead D → ∃! q : Probe (n+1), addr p q = N) :=
  ⟨dense_recovery p n,addr_inj p _,bijective p _,probe_card _,fun _ => lower,
    fun q => (addr_lt p q).trans_le (length_bound _ _),fun b => (exact_prefix p b).2⟩

theorem last_used (p : 2^24 ≤ D) (b : D ≤ n) :
    ∃! q : Probe (n+1), addr p q + 1 = total (n+1)+overhead D := by
  have e : base D < start D (n+1) :=
    (start_small (le_refl D)).symm.trans_lt (increasing p (show D < n+1 by omega))
  have u := (exact_prefix p (show D ≤ n+1 by omega)).1
  obtain ⟨q,g,f⟩ := hit p (N := start D (n+1)-1) (m := n+1) (by omega) (by omega)
  exact ⟨q,by omega,fun i h => f i (by omega)⟩

end GraphCounts.BitLayer.Compact.Dense
