import GraphCounts.HistogramTrace

/-! Bit sizes before division in the dilation and histogram digit extraction.
The bound is uniform even for an empty vertex set. -/
namespace GraphCounts.Decode
open Mark Mark.Joint Finset
variable {k : ℕ} (n : Fin k → ℕ)

def digitLimit (r : ℕ) := (2*r*r+1)*(r+1)
def digitBits (r : ℕ) := 5*(digitLimit r * digitLimit r)+1

theorem digit_poly : NatPolynomial digitBits := by
  have v := NatPolynomial.var
  have t : NatPolynomial digitLimit :=
    ((((NatPolynomial.const 2).mul v).mul v).add (.const 1)).mul (v.add (.const 1))
  exact ((NatPolynomial.const 5).mul (t.mul t)).add (.const 1)

theorem limits (r : ℕ) : r ≤ digitLimit r ∧ stretchFactor r ≤ digitLimit r ∧
    stretchFactor r*r ≤ digitLimit r ∧ r.choose 2 ≤ digitLimit r ∧ 2*r ≤ digitLimit r := by
  have h := choose_bits (le_refl r)
  unfold digitLimit stretchFactor
  rw [Nat.mul_add,Nat.mul_one]
  have e := Nat.zero_le ((2*r*r+1)*r)
  have a : r ≤ r*r := by nlinarith
  simp only [mul_assoc 2 r r] at *
  omega

theorem digit_numerator (v : ↥(tupleQueries n) → ℕ) (hv : ∀ b, v b = a b.val)
    (j : Cycles n) (i : HistogramIndex n) (hi : i ∈ (full (marks n) (planSize n) j.val).cells) :
    let N := planSize n
    let t := stretchFactor N
    (Call.value (localOracle n v j) (root n j i) * (N.factorial * t^j.val)).size ≤ digitBits N := by
  intro N t
  obtain ⟨hn,ht,hp,_,_⟩ := limits N
  have h := (root_valid n v hv j i hi).output
  have z := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hp hp)))
  have y := pow_bits (ht.trans Nat.lt_two_pow_self.le) ((Nat.le_of_lt_succ j.isLt).trans hn)
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (mul_bits z (mul_bits (fact_bits hn) y))
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold digitBits
  omega

theorem digit_denominator (N c f : ℕ) (hc : c ≤ N) :
    let t := stretchFactor N
    ((t*N).factorial * 2^((t/2)*(2*c-f))).size ≤ digitBits N := by
  intro t
  obtain ⟨_,ht,hp,_,hh⟩ := limits N
  have e := Nat.mul_le_mul ((Nat.div_le_self t 2).trans ht)
    (((Nat.sub_le (2*c) f).trans (Nat.mul_le_mul_left 2 hc)).trans hh)
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (mul_bits (fact_bits hp) (Nat.pow_le_pow_right (n := 2) (by decide) e))
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold digitBits
  omega

theorem digit_offset (i : HistogramIndex n) :
    ((2^stretchFactor (planSize n))^i.1.val).size ≤ digitBits (planSize n) := by
  obtain ⟨_,ht,_,he,_⟩ := limits (planSize n)
  have h := Nat.mul_le_mul ht ((Nat.le_of_lt_succ i.1.isLt).trans he)
  rw [← pow_mul]
  apply Nat.size_le.mpr
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold digitBits
  omega

theorem planSize_poly (k : ℕ) : NatPolynomial (poolSize k) := by
  have v := NatPolynomial.var
  have b := (((((NatPolynomial.const 2).mul v.square).add (.const 1)).mul
    (.const (2^k))).add v).add (.const 2)
  have s : NatPolynomial (scaleBound k) :=
    ((NatPolynomial.const (2+2^k)).mul (b.pow (2^k))).add (.const 2)
  exact (s.mul v).add s

end GraphCounts.Decode

namespace GraphCounts.UnaryVerifier
open Decode Mark.Joint Decode.Row Decode.Row.Tables
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def digitBound (x : ℕ) :=
  digitBits (poolSize V.groups (V.groups * groupBudget (V.steps x + 1) 6))

theorem digitBound_poly : NatPolynomial V.digitBound :=
  digit_poly.comp ((planSize_poly _).comp ((NatPolynomial.const V.groups).mul
    ((Tables.budget_poly 6).comp (V.steps_poly.add (.const 1)))))

theorem digitBound_le (x : ℕ) (b : V.Targets x) :
    digitBits (planSize (sizes b.val)) ≤ V.digitBound x := by
  apply poly_mono digit_poly
  exact ((planSize_le (sizes b.val)).trans (Nat.le_add_right _ (scaleBound V.groups
    (totalSize (sizes b.val))))).trans (poly_mono (planSize_poly _) (Layout.box_size b.val))

end GraphCounts.UnaryVerifier
