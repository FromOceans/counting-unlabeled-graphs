import GraphCounts.SparseEnvelope

/-! Sum every cycle type within the excess budget exactly once.
Filtering by the energy is unnecessary, even when both tails are used. -/
namespace GraphCounts.BitLayer.Excess
open Finset Decode

def bulk (d k b : ℕ) :=
  ∑ L ∈ lists k (d+k) 2 b, (d+k).factorial / z L * 2^(energy L-k.choose 2)

theorem waste_bound {L : List ℕ} (u : ∀ x ∈ L, 2 ≤ x) :
    waste L ≤ extra L - 2 := by
  induction L with
  | nil => simp [waste,extra]
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp u
    have := ih b
    change x-4 + waste L ≤ extra (x::L)-2
    rw [extra_cons a b]
    omega

theorem bulk_full {d k b : ℕ} (h : d-k ≤ b+2) :
    bulk d k b = Short.reduced d (d+k) := by
  have r := list_sum_ok (d := d) (k := k) (B := b) (fun _ => True)
    (fun L u l s _ => by
      have a := waste_bound u
      unfold extra at a
      omega)
  rw [reduced_sum]
  simpa [bulk] using r

theorem bulk_mono (d k : ℕ) {b c : ℕ} (h : b ≤ c) : bulk d k b ≤ bulk d k c := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro L e
  obtain ⟨l,s,u,p,w⟩ := (mem_lists _ _ _ _ _).mp e
  exact (mem_lists _ _ _ _ _).mpr ⟨l,s,u,p,w.trans h⟩

theorem bulk_le (d k b : ℕ) : bulk d k b ≤ Short.reduced d (d+k) :=
  (bulk_mono d k (Nat.le_max_left b d)).trans_eq (bulk_full (by omega))

theorem offset_le_bulk (B : ℕ → ℕ) (d k : ℕ) :
    offset B d k ≤ bulk d k (B d) := by
  unfold offset
  split
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  · exact Nat.zero_le _

theorem bulk_low (d k b : ℕ) :
    bulk d k b % 2^lowCut d k b = lowSum d k b % 2^lowCut d k b := by
  by_cases h : lowCut d k b = 0
  · simp [h,Nat.mod_one]
  let S := lists k (d+k) 2 b
  let f := fun L : List ℕ => (d+k).factorial / z L * 2^(energy L-k.choose 2)
  let p := fun L : List ℕ => energy L-k.choose 2 < lowCut d k b
  have v : 2^lowCut d k b ∣ ∑ L ∈ S.filter (fun L => ¬p L), f L := by
    apply dvd_sum
    intro L e
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (le_of_not_gt (mem_filter.mp e).2)) _
  rw [lowSum,if_neg h,bulk,← sum_filter_add_sum_filter_not S p f,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd v,add_zero,Nat.mod_mod]

end GraphCounts.BitLayer.Excess
