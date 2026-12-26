import GraphCounts.CompactRuns

/-! Charge one unit of address space per ticket, plus the boundary
reserve once per run, and separate every two physical orders. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle Finset

variable {d h k i j : ℕ} {R S : Block}

theorem area_mono (d : ℕ) : Monotone (area d) :=
  fun _ _ e => sum_le_sum (fun _ _ => Nat.sub_le_sub_right (min_le_min_right _ e) _)

theorem past_mono (d : ℕ) : Monotone (passed d) := by
  intro u v b
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2.trans_le b)⟩

theorem addr_mono (d : ℕ) : Monotone (atHeight d) := by
  intro u v e
  exact Nat.add_le_add (Nat.add_le_add_left (area_mono d e) _)
    (Nat.mul_le_mul_right _ (past_mono d e))

theorem Placed.charge (r : Placed R) : area R.d R.u + R.count ≤ area R.d R.v := by
  let gain (i : ℕ) := if R.t ≤ i ∧ i < R.t+R.w then R.v-R.u else 0
  have e : (∑ i ∈ range R.d, gain i) = R.count := by
    have l : (∑ i ∈ range (R.t+R.w), gain i) = ∑ i ∈ range R.d, gain i := by
      apply sum_subset (range_mono R.fit)
      intro i _ hi
      exact if_neg (fun h => hi (mem_range.mpr h.2))
    rw [← l,sum_range_add]
    have p : ∑ i ∈ range R.t, gain i = 0 := sum_eq_zero
      (fun i hi => if_neg (fun z => (not_le_of_gt (mem_range.mp hi)) z.1))
    rw [p,zero_add]
    have u : (∑ j ∈ range R.w, gain (R.t+j)) = ∑ _j ∈ range R.w, (R.v-R.u) :=
      sum_congr rfl (fun j hj => if_pos (by have := mem_range.mp hj; omega))
    rw [u,sum_const,card_range,smul_eq_mul,Block.count]
  unfold area
  rw [← e,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := R.rise
  unfold gain
  split
  · rename_i g
    have := r.within g.1 g.2
    omega
  · omega

theorem Placed.stop_le (r : Placed R) : R.stop ≤ atHeight R.d R.v := by
  have u : passed R.d R.u < passed R.d R.v := by
    apply card_lt_card
    have g := R.rise
    refine ⟨?_,fun e => ?_⟩
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans g⟩
    · exact lt_irrefl R.u (mem_filter.mp (e (mem_filter.mpr ⟨r.lo,g⟩))).2
  have v := Nat.mul_le_mul_right (reserve R.d) u
  rw [Nat.succ_mul] at v
  have g := r.charge
  rw [Block.stop,r.start,atHeight,atHeight]
  unfold reserve at *
  omega

theorem next (d : ℕ) : base d + bits d + 2*d*reserve d < base (d+1) := by
  rw [base,base,total,total,sum_range_succ bits,sum_range_succ]
  nlinarith [Nat.zero_le d]

theorem base_mono : StrictMono base :=
  strictMono_nat_of_lt_succ fun d =>
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_lt (next d)

theorem Placed.limits (r : Placed R) (b : R.covers i h) :
    base R.d ≤ R.order i h ∧ R.order i h < base (R.d+1) := by
  have e := R.bounds b
  constructor
  · apply le_trans _ e.1
    rw [r.start,atHeight]
    omega
  · apply e.2.trans_le
    apply r.stop_le.trans
    apply le_trans _ (next R.d).le
    exact Nat.add_le_add (Nat.add_le_add_left (sum_le_sum
      (fun j _ => Nat.sub_le_sub_right (min_le_right _ _) _)) _)
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (edges_le R.d)))

theorem Placed.before (r : Placed R) (s : Placed S) (e : R.d = S.d) (l : R.u < S.u) :
    R.stop ≤ S.start := by
  rw [s.start,← e]
  exact r.stop_le.trans (addr_mono _ (r.gap S.u (e.symm ▸ s.lo) l))

theorem Placed.disjoint (r : Placed R) (s : Placed S) (a : R.covers i h)
    (b : S.covers j k) (e : R.order i h = S.order j k) : R = S := by
  have c := r.limits a
  have f := s.limits b
  have g : R.d = S.d := by
    rcases lt_trichotomy R.d S.d with l|l|l
    · have : base (R.d+1) ≤ base S.d := base_mono.monotone l; omega
    · exact l
    · have : base (S.d+1) ≤ base R.d := base_mono.monotone l; omega
  apply r.unique s g
  have := R.bounds a
  have := S.bounds b
  rcases lt_trichotomy R.u S.u with l|l|l
  · have := r.before s g l; omega
  · exact l
  · have := s.before r g.symm l; omega

end GraphCounts.BitLayer.Compact
