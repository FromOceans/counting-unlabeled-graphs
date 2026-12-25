import GraphCounts.BoxMachine

/-! Unary band parameters. The powers used to test logarithm thresholds
are computed in binary. Only the selected power needs a unary bound. -/
namespace GraphCounts.While.Params
open Finset Decode Decode.Row
variable {X : Type} {C : Params X} {r m i j : X → ℕ}

theorem Large.le (a : C.Large i) (b : C.Large j) :
    C.Checks (fun z => i z ≤ j z) := by
  have h := ((Large.const C 1).sub (a.sub b)).small (Small.const C 1)
    (fun _ => Nat.sub_le _ _)
  exact ⟨_,h,fun _ => by omega⟩

theorem Small.logTwo (a : C.Small r) :
    C.Small (fun z => Nat.log 2 (r z+1)) := by
  have eq (n : ℕ) : Nat.log 2 (n+1) =
      ((range (n+1)).filter (fun i => 2^(i+1) ≤ n+1)).card := by
    have e : (range (n+1)).filter (fun i => 2^(i+1) ≤ n+1) = range (Nat.log 2 (n+1)) := by
      ext i
      simp only [mem_filter,mem_range,← Nat.le_log_iff_pow_le (by decide : 1 < 2)
        (by omega : n+1 ≠ 0)]
      have := Nat.log_le_self 2 (n+1)
      omega
    rw [e,card_range]
  simp only [eq]
  exact count_below a.succ (fun z k => 2^(k+1) ≤ r z+1)
    ((Large.shift (index_small a.succ).succ).le (a.succ.weaken a.succ).large)

theorem Small.denom (a : C.Small r) : C.Small (fun z => denominator (r z)) :=
  (Large.shift (a.logTwo.add (Small.const C 8))).small (a.succ.mul (Small.const C 256))
    (fun z => (denominator_bounds (r z)).2)

theorem Small.bandScale (a : C.Small r) (l : ℕ) : C.Small (fun z => scale (r z) l) :=
  a.denom.poly ((Mark.Joint.NatPolynomial.var.pow 4).pow (2^l))

theorem band_card (x y : ℕ) :
    (primeBand x y).card = (initialPrimes y).card - (initialPrimes x).card := by
  have mono : Monotone initialPrimes := fun _ _ h =>
    filter_subset_filter _ (range_mono h)
  rcases le_total x y with h|h
  · exact card_sdiff_of_subset (mono h)
  · rw [primeBand,sdiff_eq_empty_iff_subset.mpr (mono h),card_empty,
      Nat.sub_eq_zero_of_le (card_le_card (mono h))]

theorem pass_check (l : ℕ) (a : C.Small r) (b : C.Small m) (x : C.Small i) (y : C.Small j) :
    C.Checks (fun z => passes (r z) (m z) l (i z,j z) = true) := by
  have s := a.bandScale l
  have t := a.denom
  simp only [passes,decide_eq_true_eq,band_card]
  exact (s.le x).and ((x.le y).and ((y.le ((Small.const C 2).mul s)).and
    (((t.mul y).le (t.succ.mul x)).and ((y.primeCount.sub x.primeCount).eq b))))

end GraphCounts.While.Params
