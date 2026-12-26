import GraphCounts.SparseOrders

namespace GraphCounts.BitLayer.Sparse
open Finset

def prefixPlan (B : ℕ → ℕ) : ℕ → Plan
  | 0 => Plan.empty
  | n+1 => (prefixPlan B n).join (layer B (n+1)).plan

def select (B : ℕ → ℕ) (N : ℕ) := (prefixPlan B N).digit N

noncomputable def probe (B : ℕ → ℕ) (N : ℕ) := bit (N.factorial*a N) (select B N)

variable (B : ℕ → ℕ)

theorem prefix_fits (n : ℕ) : (prefixPlan B n).Fits 0 (layer B n).stop := by
  induction n with
  | zero => simp [prefixPlan,Plan.empty,Plan.Fits]
  | succ n ih =>
    have p : (prefixPlan B n).Fits 0 (origin B (n+1)) := by
      intro N h
      exact ⟨Nat.zero_le _,((ih N h).2).trans_le (end_le B n)⟩
    rw [prefixPlan]
    exact Plan.fits_join p (layer_valid B _).fits (Nat.zero_le _) (layer_valid B _).lower


theorem prefix_before (n : ℕ) : (prefixPlan B n).Fits 0 (origin B (n+1)) :=
  fun N h => ⟨Nat.zero_le _,((prefix_fits B n N h).2).trans_le (end_le B n)⟩

theorem prefix_limit {n N : ℕ} (h : N ∈ (prefixPlan B n).orders) : N < 64*(n+1)^4 :=
  (prefix_fits B n N h).2.trans_le (order_bound B n)

theorem shared {n N : ℕ} (h : N ∈ (prefixPlan B n).orders) (m : ℕ) (le : n ≤ m) :
    N ∈ (prefixPlan B m).orders ∧ (prefixPlan B m).digit N = (prefixPlan B n).digit N := by
  induction m,le using Nat.le_induction with
  | base => exact ⟨h,rfl⟩
  | succ m _ ih =>
    rw [prefixPlan]
    exact ⟨mem_union.mpr (.inl ih.1),by simp only [Plan.join,if_pos ih.1,ih.2]⟩

theorem select_eq {n N : ℕ} (h : N ∈ (prefixPlan B n).orders) :
    select B N = (prefixPlan B n).digit N := by
  induction n with
  | zero => simp [prefixPlan,Plan.empty] at h
  | succ n ih =>
    by_cases l : n+1 ≤ N
    · exact (shared B h _ l).2
    rw [prefixPlan] at h ⊢
    have e : N ∈ (prefixPlan B n).orders := by
      rcases mem_union.mp h with u|u
      · exact u
      have a := (layer_valid B (n+1)).fits _ u
      have v := origin_min B (n+1)
      nlinarith
    simp only [Plan.join,if_pos e,ih e]

theorem prefix_replies {n : ℕ} {r : ℕ → ℕ}
    (h : ∀ N ∈ (prefixPlan B n).orders, r N = probe B N) :
    ∀ d, 1 ≤ d → d ≤ n → (layer B d).plan.Replies r := by
  have u : (prefixPlan B n).Replies r := by
    intro N hN
    rw [h N hN,probe,select_eq B hN]
  clear h
  induction n with
  | zero => intro d hd a; omega
  | succ n ih =>
    rw [prefixPlan] at u
    obtain ⟨p,q⟩ := Plan.join_replies (prefix_before B n) (layer_valid B _).fits u
    intro d hd l
    rcases Nat.eq_or_lt_of_le l with e|e
    · exact e.symm ▸ q
    · exact ih p d hd (Nat.le_of_lt_succ e)

end GraphCounts.BitLayer.Sparse
