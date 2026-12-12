import GraphCounts.InterpolationBounds
import GraphCounts.QueryBounds

/-! Bit bounds for one marked refinement, including the operands of the
integer divisions. All bounds are uniform in the selected mark and cell. -/
namespace GraphCounts.Mark
open Decode Plan Joint

structure Fits (p : Plan) (R : ℕ) : Prop where
  n : p.n ≤ R
  c : p.c ≤ R
  d : p.d ≤ R
  B : p.B ≤ R
  H : p.H ≤ R
  S : p.S ≤ R
  x : p.x ≤ R
  N : ∀ j ≤ p.B, p.N j ≤ R
  C : ∀ j ≤ p.B, p.C j ≤ R

theorem fits_make {n c d r : ℕ} (hn : n ≤ r) (hc : c ≤ r) (hd : d ≤ r) :
    Fits (make n c d) (nextSize r) := by
  let p := make n c d
  obtain ⟨_,e,le⟩ := next_le hn hc hd ⟨p.B,Nat.lt_succ_self _⟩
  change p.x + p.B ≤ nextSize r at e
  have h : p.S + p.H ≤ p.t := by
    change p.S + p.H ≤ 32*(p.S+p.B+p.d+p.δ+p.c+1)
    have : p.H ≤ p.δ := Nat.le_add_left _ _
    omega
  have t : p.t ≤ p.x := by
    change p.t ≤ 64*(p.t+1)^2
    nlinarith
  refine ⟨hn.trans le,hc.trans le,hd.trans le,?_,?_,?_,?_,?_,?_⟩
  · exact (Nat.le_add_left _ _).trans e
  · exact (Nat.le_add_left _ _).trans (h.trans (t.trans ((Nat.le_add_right _ _).trans e)))
  · exact (Nat.le_add_right _ _).trans (h.trans (t.trans ((Nat.le_add_right _ _).trans e)))
  · exact (Nat.le_add_right _ _).trans e
  · exact fun j hj => (next_le hn hc hd ⟨j,Nat.lt_succ_of_le hj⟩).1
  · exact fun j hj => (next_le hn hc hd ⟨j,Nat.lt_succ_of_le hj⟩).2.1

namespace Fits
variable {p : Plan} {R b h : ℕ} (f : Fits p R)
def cap (R : ℕ) := R + R*R
theorem cap_poly : NatPolynomial cap := NatPolynomial.var.add (NatPolynomial.var.mul .var)
theorem le_cap : R ≤ cap R := Nat.le_add_right _ _
theorem prod_cap {x y : ℕ} (a : x ≤ R) (b : y ≤ R) : x*y ≤ cap R :=
  (Nat.mul_le_mul a b).trans (Nat.le_add_left _ _)

def bits (R : ℕ) := 9 * (cap R * cap R) + 1
theorem bits_poly : NatPolynomial bits :=
  ((NatPolynomial.const 9).mul (cap_poly.mul cap_poly)).add (.const 1)

theorem power {x y : ℕ} (a : x ≤ R) (b : y ≤ R) :
    x^y ≤ 2^(cap R * cap R) :=
  pow_bits ((a.trans le_cap).trans Nat.lt_two_pow_self.le) (b.trans le_cap)

theorem two {x : ℕ} (a : x ≤ cap R) : 2^x ≤ 2^(cap R * cap R) :=
  Nat.pow_le_pow_right (by decide) (a.trans (by nlinarith [Nat.zero_le (cap R)]))

include f

theorem anchor {j : ℕ} (hj : j ≤ R) :
    2^U p.d j ≤ 2^(2*(cap R * cap R)) :=
  Nat.pow_le_pow_right (by decide) (U_bits (prod_cap f.d hj) (hj.trans le_cap))

theorem divisor_bound {j : ℕ} (hj : j ≤ p.B) :
    divisor (p.N j) (p.C j) p.d ≤ 2^(cap R * cap R + 2*(cap R * cap R)) :=
  mul_bits (fact_bits ((f.N j hj).trans le_cap)) (f.anchor (f.C j hj))

theorem scaled_bound {j v : ℕ} (hj : j ≤ p.B) (hv : v ≤ 2^(2*(cap R * cap R))) :
    (scale (p.C j) p.d p.S p.B p.H * v).size ≤ bits R := by
  have w := W_bits (f.S.trans le_cap) (prod_cap f.d f.B) (f.B.trans le_cap)
  have e := mul_bits (mul_bits (mul_bits (mul_bits w (power f.d (f.C j hj)))
    (fact_bits ((f.C j hj).trans le_cap))) (two (prod_cap f.H (f.C j hj)))) hv
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt e
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold bits
  omega

theorem offset_bound {j : ℕ} (hj : j ≤ p.B) (h : ℕ) :
    (2^(p.C j))^(p.H-h) ≤ 2^(cap R * cap R) := by
  rw [← pow_mul]
  exact two (prod_cap (f.C j hj) ((Nat.sub_le _ _).trans f.H))

theorem samples (v : Fin (p.B+1) → ℕ) (h : ℕ) :
    Newton.bounded p.B R (p.sample v h) := by
  intro j hj
  rw [Plan.sample,dif_pos (show j < p.B+1 by omega),readBlock]
  exact (Nat.mod_lt _ (by positivity)).le.trans (Nat.pow_le_pow_right (by decide) (f.C j hj))

theorem recovered (v : Fin (p.B+1) → ℕ) (hb : b ≤ p.B) (h : ℕ) :
    p.recoverT v b h ≤ 2^R :=
  (Nat.div_le_self _ _).trans (Newton.coefficients (x := p.x) (f.samples v h) b hb)

theorem numerator (v : Fin (p.B+1) → ℕ) (hb : b ≤ p.c) (hc : p.c ≤ p.B) (h : ℕ) :
    (p.n.factorial * 2^U p.d p.c * p.recoverT v b h).size ≤ bits R := by
  have e := mul_bits (mul_bits (fact_bits (f.n.trans le_cap)) (f.anchor f.c))
    ((f.recovered v (hb.trans hc) h).trans (two le_cap))
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt e
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold bits
  omega



theorem multiplier_bits (hb : b ≤ p.B) (hh : h ≤ p.H) :
    (multiplier p.d p.S p.B (sizeAt p.n p.c p.d) h b).size ≤ bits R := by
  have small := hb.trans f.B
  have e1 := fact_bits (small.trans le_cap)
  have e2 := (Nat.div_le_self p.S.factorial (sizeAt p.n p.c p.d b).factorial).trans
    (fact_bits (f.S.trans le_cap))
  have e3 := power f.d small
  have e4 := (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le (U p.d p.B) (U p.d b))).trans
    (f.anchor f.B)
  have e5 := two (prod_cap (hh.trans f.H) small)
  unfold multiplier
  rw [pow_add]
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (mul_bits (mul_bits (mul_bits e1 e2) e3) (mul_bits e4 e5))
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold bits
  omega

theorem den_bits (hb : b ≤ p.c) (hh : h ≤ p.H) :
    (den p.n p.c p.d b h).size ≤ bits R := by
  have small := (Nat.sub_le p.c b).trans f.c
  have e1 := fact_bits (((Nat.sub_le p.n (p.d*(p.c-b))).trans f.n).trans le_cap)
  have e2 := mul_bits (power f.d small) (fact_bits (small.trans le_cap))
  have e3 := mul_bits (f.anchor (hb.trans f.c)) (two (prod_cap (hh.trans f.H) small))
  unfold den
  rw [pow_add]
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (mul_bits (mul_bits e1 e2) e3)
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold bits
  omega

theorem backsub {k : ℕ} {g : ℕ → ℕ} (v : Fin (p.B+1) → ℕ)
    (e : Newton.Reached p.B (p.sample v h) (k+1) g) (S : Finset ℕ)
    (hs : S ⊆ Finset.range (k+1)) :
    (∑ j ∈ S, fastChoose p.x (j+1) *
      cacheRow (k+1) (interpolate p.x k (cacheRow (k+1) (delta g))) j).size ≤
      Newton.width R R R := by
  apply (Newton.backsub_bits (x := p.x) (f.samples v h) e S hs).trans
  unfold Newton.width
  have := Nat.mul_le_mul f.x f.x
  have := f.B
  omega

end Fits
end GraphCounts.Mark