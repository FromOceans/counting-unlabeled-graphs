import GraphCounts.PrimeGridLimit

/-! Parameters from the bit length alone. A successful return is
valid without a lower threshold on D. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def gridScale (D : ℕ) := D.size + D.size.size
def gridDim (D : ℕ) := (D/gridScale D).sqrt
def gridStart (D k t : ℕ) := (D+k*t-2*k*k)/(4*k)
def gridGain (D k B : ℕ) := min (gridBits k B-gridLoss k B) (D-(1+gridBits k B))

def gridPlan (D : ℕ) : Option ℕ :=
  let k := gridDim D
  let B := gridStart D k (gridScale D)
  let a := gridGain D k B
  if 8 ≤ B ∧ 0 < k ∧ gridLoss k B + a ≤ gridBits k B ∧
      1+a+gridBits k B ≤ D then some a else none

theorem grid_plan_ok {n D a : ℕ} (h : gridPlan D = some a) (v : 2^D ≤ n)
    {L : List ℕ} (nd : L.Nodup) (all : ∀ x, 0 < x → x ≤ n → x ∈ L) :
    2^(2^a) ≤ orderRank n L := by
  unfold gridPlan at h
  dsimp only at h
  split at h
  · next u =>
      obtain ⟨b,c,s,t⟩ := u
      have e := Option.some.inj h
      rw [e] at s t
      exact any_order_bound b c s ((Nat.pow_le_pow_right (by decide) t).trans v) nd all
  · contradiction

theorem grid_dim_bounds {D t k : ℕ} (p : 0 < t) (h : k = (D/t).sqrt) :
    k^2*t ≤ D ∧ D < (k+1)^2*t := by
  subst k
  constructor
  · exact (Nat.le_div_iff_mul_le p).mp (Nat.le_sqrt'.mp le_rfl)
  · exact (Nat.div_lt_iff_lt_mul p).mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))

theorem grid_round {D t k : ℕ} (p : 8 ≤ t) (r : t ≤ k)
    (l : k^2*t ≤ D) (u : D < (k+1)^2*t) :
    let B := gridStart D k t
    8 ≤ B ∧ 2*gridBits k B ≤ D+k*t ∧ D+k*t ≤ 2*gridBits k B+4*k ∧
      2*axisBits k B ≤ k*t+8*k := by
  let B := gridStart D k t
  have kp : 0 < k := by omega
  have w : 2*k*k ≤ D+k*t := by nlinarith [Nat.mul_le_mul_left (k^2) p]
  have a : 4*k*B ≤ D+k*t-2*k*k := Nat.mul_div_le _ _
  have b : D+k*t-2*k*k < 4*k*(B+1) := Nat.lt_mul_div_succ _ (by positivity)
  have z := Nat.sub_add_cancel w
  change 8 ≤ B ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! v
    nlinarith [Nat.mul_le_mul_left (k^2) p,Nat.mul_le_mul_left (4*k) (show B+1 ≤ 8 by omega)]
  · change 2*gridBits k B ≤ _
    unfold gridBits
    nlinarith only [a,z]
  · change _ ≤ 2*gridBits k B+4*k
    unfold gridBits
    nlinarith only [b,z]
  · change 2*axisBits k B ≤ _
    unfold axisBits
    apply Nat.le_of_mul_le_mul_left _ kp
    nlinarith only [a,z,u,Nat.mul_le_mul_left k r,r,Nat.le_mul_of_pos_left k kp]

end GraphCounts.BitLayer.OnePass.Cut
