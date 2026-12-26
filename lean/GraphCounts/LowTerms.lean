import GraphCounts.ExcessFloor

/-! The dual use of the short lists. Their low terms determine
a residue of the full coefficient even in the presence of carries. -/
namespace GraphCounts.BitLayer.Excess
open Finset Decode
open Extremal (family)

def lowCut (d k B : ℕ) :=
  let r := d-k
  if 5*r ≤ k then baseFloor k r + (k-3*r)*(B+1) else 0

def lowSum (d k B : ℕ) :=
  let t := lowCut d k B
  if t = 0 then 0 else
    ∑ L ∈ (lists k (d+k) 2 B).filter (fun L => energy L-k.choose 2 < t),
      (d+k).factorial / z L * 2^(energy L-k.choose 2)

theorem low_support {d k B : ℕ} {L : List ℕ} (a : k ≤ d)
    (u : ∀ x ∈ L, 2 ≤ x) (l : L.length = k) (s : L.sum = d+k)
    (b : energy L-k.choose 2 < lowCut d k B) : waste L ≤ B := by
  by_cases e : 5*(d-k) ≤ k
  · rw [lowCut,if_pos e] at b
    have t := low_stability u l (by omega) e
    by_contra! h
    have := Nat.mul_le_mul_left (k-3*(d-k)) (show B+1 ≤ waste L from h)
    omega
  · rw [lowCut,if_neg e] at b
    omega

theorem low_residue {d k : ℕ} (B : ℕ) (a : k ≤ d) :
    Short.reduced d (d+k) % 2^(lowCut d k B) = lowSum d k B % 2^(lowCut d k B) := by
  by_cases h : lowCut d k B = 0
  · simp [h,Nat.mod_one]
  let f := fun p : PermN (d+k) => exponent (d := d) (k := k) p
  let t := lowCut d k B
  have e : lowSum d k B = ∑ p ∈ (family d k).filter (fun p => f p < t), 2^(f p) := by
    rw [lowSum,if_neg h]
    exact list_sum_ok (fun i => i < t)
      (fun _ u l s b => low_support a u l s b)
  have v : 2^t ∣ ∑ p ∈ (family d k).filter (fun p => ¬ f p < t), 2^(f p) := by
    apply dvd_sum
    intro p hp
    exact Nat.pow_dvd_pow 2 (le_of_not_gt (mem_filter.mp hp).2)
  rw [reduced_sum,e,← sum_filter_add_sum_filter_not (family d k) (fun p => f p < t)
    (fun p => 2^(f p)),Nat.add_mod,Nat.mod_eq_zero_of_dvd v,add_zero,Nat.mod_mod]

theorem low_digit {d k h : ℕ} (B : ℕ) (a : k ≤ d) (b : h < lowCut d k B) :
    bit (lowSum d k B) h = bit (Short.reduced d (d+k)) h := by
  rw [← low_bit _ b,← low_residue B a,low_bit _ b]

end GraphCounts.BitLayer.Excess
