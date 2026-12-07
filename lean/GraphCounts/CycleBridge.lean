import GraphCounts.Periods
import GraphCounts.FixedPairs
import GraphCounts.Reduction

/-! From permutation powers to the manuscript's cycle-list formulas.
The results apply to any ordering of the full partition, including ones. -/
namespace GraphCounts
noncomputable section
open Finset Equiv Decode
variable {n : ℕ}

theorem support_is_moved (p : PermN n) : p.support = moved p := by
  ext x
  simp [moved]

theorem power_support (p : PermN n) (k : ℕ) :
    (p^k).support.card + (p.cycleType.map (fun x => pulse x k)).sum = p.support.card := by
  induction p using Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles p hp =>
    rw [hp.cycleType,Multiset.map_singleton,Multiset.sum_singleton,← hp.orderOf,pulse]
    by_cases h : orderOf p ∣ k
    · rw [if_pos h,orderOf_dvd_iff_pow_eq_one.mp h]
      simp
    · rw [if_neg h,add_zero,hp.support_pow_eq_iff.mpr h,hp.orderOf]
  | induction_disjoint p q h _ ih jh =>
    rw [h.commute.mul_pow,(h.pow_disjoint_pow k k).card_support_mul,h.cycleType_mul,
        Multiset.map_add,Multiset.sum_add,h.card_support_mul]
    omega

theorem full_period {p : PermN n} {L : List ℕ} (h : (L : Multiset ℕ) = p.partition.parts) :
    Periodic (orderOf p) L := by
  intro x hx
  have hm : x ∈ p.partition.parts := h ▸ (show x ∈ (L : Multiset ℕ) from hx)
  refine ⟨p.partition.parts_pos hm,?_⟩
  rw [Perm.parts_partition,Multiset.mem_add] at hm
  rcases hm with hm | hm
  · exact Perm.dvd_of_mem_cycleType hm
  · rw [(Multiset.mem_replicate.mp hm).2]
    exact one_dvd _

theorem fixed_trace {p : PermN n} {L : List ℕ} (h : (L : Multiset ℕ) = p.partition.parts)
    (k : ℕ) : (stays (p^k)).card = traceCycles L k := by
  have hp := power_support p k
  have hm := moving_split (p^k)
  have hu := moving_split p
  rw [← support_is_moved] at hm hu
  have hh : traceCycles L k = (p.partition.parts.map (fun x => pulse x k)).sum := by
    rw [← h]; simp [traceCycles]
  rw [hh,Perm.parts_partition,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
    Multiset.sum_replicate,Fintype.card_fin]
  simp only [pulse,one_dvd,if_true,smul_eq_mul,mul_one] at hp ⊢
  omega

theorem sum_powers (p : PermN n) (f : PermN n → ℕ) :
    (∑ q : Cyc p, f q.val) = ∑ k ∈ range (orderOf p), f (p^k) := by
  rw [← Equiv.sum_comp (finEquivZPowers (isOfFinOrder_of_finite p)) (fun q => f q.val),
    ← Fin.sum_univ_eq_sum_range (fun k => f (p^k))]
  rfl

theorem trace_first {M : ℕ} {L : List ℕ} (h : Periodic M L) :
    (∑ k ∈ range M, traceCycles L k) = L.length*M := by
  have he : F 1 L = L.length := by
    clear h
    induction L with
    | nil => rfl
    | cons x L ih =>
      change Nat.gcd 1 x + F 1 L = _
      simp [ih,add_comm]
  simpa [he] using trace_stride h (show 0 < 1 by decide)

theorem cycles_eq_length {p : PermN n} {L : List ℕ}
    (h : (L : Multiset ℕ) = p.partition.parts) : cycles p = L.length := by
  have hh := avg_moved p
  rw [sum_powers p (fun q => (moved q).card),Fintype.card_zpowers] at hh
  have he := sum_congr (s₁ := range (orderOf p)) rfl (fun k _ => moving_split (p^k))
  rw [sum_add_distrib,hh,sum_const,card_range,smul_eq_mul] at he
  simp only [fixed_trace h,trace_first (full_period h)] at he
  have hc : deficit p + cycles p = n := Nat.sub_add_cancel (cycles_le p)
  apply Nat.eq_of_mul_eq_mul_right (orderOf_pos p)
  nlinarith only [he,congrArg (fun i => i*orderOf p) hc]

theorem energy_eq_orbits {p : PermN n} {L : List ℕ}
    (h : (L : Multiset ℕ) = p.partition.parts) : E p = energy L := by
  have ht := full_period h
  have he := avg_edges p
  rw [sum_powers p (fun q => (stable q).card),Fintype.card_zpowers] at he
  have ha := sum_congr (s₁ := range (orderOf p)) rfl (fun k _ => stable_identity (p^k))
  have hs (k : ℕ) : (p^k)^2 = p^(2*k) := by rw [← pow_mul,mul_comm k]
  simp only [hs,fixed_trace h,sq (traceCycles L _),sum_add_distrib,← mul_sum,he,
    trace_first ht,trace_product ht ht,trace_stride ht (show 0 < 2 by decide)] at ha
  apply Nat.eq_of_mul_eq_mul_right (orderOf_pos p)
  nlinarith only [ha,congrArg (fun i => i*orderOf p) (energy_eq L),
    congrArg (fun i => i*orderOf p) (odd_F L)]

end
end GraphCounts
