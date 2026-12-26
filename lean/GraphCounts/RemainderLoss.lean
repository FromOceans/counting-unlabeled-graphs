import GraphCounts.PascalParity

/-! Discrete correction to the orbit bound. Between two adjacent
integer means, a single affine function majorizes every gcd row. -/
namespace GraphCounts.BitLayer.Triangle
open Finset Taper Decode

theorem affine_row {L : List ℕ} {q r k x : ℕ} (a : L.length = k)
    (s : L.sum = k*q+r) (b : r ≤ k) (u : ∀ y ∈ L, 0 < y) (hx : 0 < x) :
    F x L ≤ r*x + (k-r)*q := by
  have ⟨v,w⟩ := F_bounds x L hx u
  rw [a] at v
  rw [s] at w
  have e := Nat.sub_add_cancel b
  by_cases t : x ≤ q
  · nlinarith only [v, Nat.mul_le_mul_left (k-r) t, congrArg (· * x) e]
  · nlinarith only [w, Nat.mul_le_mul_left r (show q+1 ≤ x by omega), congrArg (· * q) e]

theorem energy_loss {L : List ℕ} {q r k : ℕ} (a : L.length = k)
    (s : L.sum = k*q+r) (b : r ≤ k) (u : ∀ y ∈ L, 0 < y) :
    2*energy L + r*(k-r) ≤ k*L.sum := by
  have bound (R : List ℕ) (h : ∀ x ∈ R, 0 < x) :
      G L R ≤ r*R.sum + (k-r)*q*R.length := by
    induction R with
    | nil => simp [G,F]
    | cons x xs ih =>
      obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
      rw [G_cons,List.sum_cons,List.length_cons]
      nlinarith only [affine_row a s b u hx, ih ht]
  have g := bound L u
  rw [← energy_eq,a] at g
  nlinarith only [g, Nat.zero_le (oddCount L), congrArg (fun i => i*(k-r)) s,
    congrArg (· * L.sum) (Nat.sub_add_cancel b)]

def penalty (d k : ℕ) := (d%k)*(k-d%k)
def ceiling (d k : ℕ) := (k*(d+1)-penalty d k)/2
def sharpTop (d i : ℕ) := 1 + d.size*col d i + ceiling d (i+1)

theorem cycle_ceiling {d k : ℕ} {p : PermN (d+k)} (a : deficit p = d)
    (f : moved p = univ) (b : 0 < k) :
    E p + (d+k)*d ≤ (d+k).choose 2 + skip d + ceiling d k := by
  obtain ⟨L,s,h,m,t⟩ := full_cycles p f
  have v := energy_loss (q := d/k+1) (show L.length = k by omega)
    (show L.sum = k*(d/k+1)+d%k by rw [Nat.mul_succ]; have := Nat.div_add_mod d k; omega)
    (Nat.mod_lt _ b).le (fun x hx => lt_of_lt_of_le (by decide : 0 < 2) (h x hx))
  rw [s,← t] at v
  have e : 2*(E p+(d+k)*d)+penalty d k ≤
      2*((d+k).choose 2 + skip d) + k*(d+1) := by
    unfold penalty skip
    nlinarith only [v,two_choose (d+k),two_choose (d+1)]
  unfold ceiling
  omega

theorem sharp_bound {d i : ℕ} (b : i < d) :
    Short.reduced d (col d i) < 2^sharpTop d i := by
  unfold sharpTop col
  rw [show d+1+i = d+(i+1) by omega]
  let k := i+1
  let S := (stratum (d+k) d).filter (fun p => moved p = univ)
  have u : S.card ≤ 2^(d.size*(d+k)) := by
    have e := S.card_le_univ
    rw [Fintype.card_perm,Fintype.card_fin] at e
    exact e.trans (paired (by unfold k; omega))
  have v : coeff d (d+k) ≤ 2^(d.size*(d+k)) * 2^(skip d + ceiling d k) := by
    apply le_trans (b := ∑ _p ∈ S, 2^(skip d + ceiling d k))
    · apply sum_le_sum
      intro p hp
      have g := (mem_filter.mp (mem_filter.mp hp).1).2
      have := cycle_ceiling g (mem_filter.mp hp).2 (Nat.succ_pos i)
      rw [normWeight,g]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ u
  rw [← Short.factor,← pow_add] at v
  apply Nat.lt_of_mul_lt_mul_left (a := 2^skip d)
  rw [← pow_add]
  apply v.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  unfold k
  omega

theorem penalty_le {d k : ℕ} (a : k ≤ d) (b : 0 < k) :
    penalty d k ≤ (d-k)*k := by
  have u := Nat.mul_le_mul_left k ((Nat.le_div_iff_mul_le b).mpr
    (show 1*k ≤ d by simpa using a))
  have := Nat.div_add_mod d k
  exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)

theorem zeros_lt {d i : ℕ} (a : i < d) : zeros d i < sharpTop d i := by
  have b : forced d i ≤ (i+1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have g : 2*zeros d i + penalty d (i+1) ≤ (i+1)*(d+1) := by
    unfold zeros
    nlinarith only [b,two_choose (i+1),penalty_le a (Nat.succ_pos _),
      congrArg (· * (i+1)) (Nat.sub_add_cancel (show i+1 ≤ d from a))]
  unfold sharpTop ceiling
  omega

theorem sharp_saving (d i : ℕ) :
    2*sharpTop d i + penalty d (i+1) ≤ 2*beginAt d (i+1) := by
  rw [beginAt,if_neg (Nat.succ_ne_zero _)]
  unfold sharpTop col extra Taper.slope
  have e : penalty d (i+1) ≤ (i+1)*(d+1) := by
    rw [mul_comm]
    exact Nat.mul_le_mul ((Nat.mod_le _ _).trans (Nat.le_succ _)) (Nat.sub_le _ _)
  have v : 2*ceiling d (i+1) + penalty d (i+1) ≤ (i+1)*(d+1) := by unfold ceiling; omega
  nlinarith only [v,Nat.mul_le_mul_right (i+1) (show d+1 ≤ 2*((d+4)/2) by omega),
    Nat.zero_le d]

theorem sharp_last {d i : ℕ} (a : i < d) : sharpTop d i ≤ sharpTop d (d-1) := by
  unfold sharpTop ceiling
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) ?_
  · unfold col; omega
  · rw [show d-1+1 = d by omega,show penalty d d = 0 by simp [penalty],Nat.sub_zero]
    exact Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ a))

end GraphCounts.BitLayer.Triangle
