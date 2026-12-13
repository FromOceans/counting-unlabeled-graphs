import GraphCounts.ScaleSetup

/-! Count the primes in a half-open interval by one scan of the upper
prefix. This also works for reversed endpoints and the empty interval. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint Finset

def intervalCheck (a x : ℕ) :=
  (Check.le (lit a) (lit x)).both (primeCheck x)

def interval (a b : ℕ) :=
  (List.range b).filter fun x => (intervalCheck a x).ok

theorem interval_set (a b : ℕ) : (interval a b).toFinset = primeBand a b := by
  ext x
  simp only [interval,List.mem_toFinset,List.mem_filter,List.mem_range,intervalCheck,Check.both,
    Check.le,Check.test,lit,Bool.and_eq_true,decide_eq_true_eq,prime_ok,Trial.prime_iff,mem_band]
  tauto

theorem interval_len (a b : ℕ) : (interval a b).length = (primeBand a b).card := by
  have nd : (interval a b).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd,interval_set]

theorem interval_le (a b : ℕ) : (interval a b).length ≤ b :=
  (List.length_filter_le _ _).trans (List.length_range.le)

def intervalFee (a b : ℕ) := (Check.all (intervalCheck a) (List.range b)).fee

theorem interval_bound :
    ∃ P, NatPolynomial P ∧ ∀ {a b r : ℕ}, a ≤ r → b ≤ r → intervalFee a b ≤ P r := by
  obtain ⟨P,hP,p⟩ := prime_bound
  obtain ⟨Q,hQ,q⟩ := Check.test_bound (fun x y => decide (x ≤ y))
    (scalar PairInput.hx) (scalar PairInput.hy)
  have w := ((hQ.add hP).add (.const 1)).add (.const 1)
  refine ⟨_,(NatPolynomial.const 1).add (NatPolynomial.var.mul w),?_⟩
  intro a b r ha hb
  have each (x) (hx : x ∈ List.range b) : (intervalCheck a x).fee ≤ Q r + P r + 1 := by
    have h := (List.mem_range.mp hx).le.trans hb
    exact Nat.add_le_add_right (Nat.add_le_add (q ⟨r,a,x,ha,h⟩) (p h)) 1
  exact (Check.all_fee (f := intervalCheck a) _ each).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (List.length_range.le.trans hb)) 1)

def rangeTest (s d m x y z : ℕ) :=
  let a := Check.le (lit s) (lit x)
  let b := Check.le (lit x) (lit y)
  let c := Check.le (lit y) (bin .mul (lit 2) (lit s))
  let e := Check.le (bin .mul (lit d) (lit y))
    (bin .mul (bin .add (lit d) (lit 1)) (lit x))
  a.both (b.both (c.both (e.both (Check.eq (lit z) (lit m)))))

structure RangeInput where
  r : ℕ
  s : ℕ
  d : ℕ
  m : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  hs : s ≤ r
  hd : d ≤ r
  hm : m ≤ r
  hx : x ≤ r
  hy : y ≤ r
  hz : z ≤ r

theorem range_control : Check.Bounded RangeInput.r
    (fun i => rangeTest i.s i.d i.m i.x i.y i.z) := by
  have s := scalar RangeInput.hs
  have d := scalar RangeInput.hd
  have m := scalar RangeInput.hm
  have x := scalar RangeInput.hx
  have y := scalar RangeInput.hy
  have z := scalar RangeInput.hz
  let le := fun a b : ℕ => decide (a ≤ b)
  have e := Check.test_bound le (d.bin y .mul) ((d.bin (constant 1) .add).bin x .mul)
  exact (Check.test_bound le s x).both ((Check.test_bound le x y).both
    ((Check.test_bound le y ((constant 2).bin s .mul)).both
      (e.both (Check.test_bound (fun a b => decide (a = b)) z m))))

end GraphCounts.Arithmetic
