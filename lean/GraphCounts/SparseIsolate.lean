import GraphCounts.SparseLoss

namespace GraphCounts.BitLayer.Sparse
open Finset Polynomial
variable {T D M m p w : ℕ}

noncomputable def annihilator (T : ℕ) (R : Runs) : ℤ[X] :=
  ∏ q ∈ R, runPoly T q.1 q.2

def denom (R : Runs) := ∏ q ∈ R, q.2.factorial

theorem annihilator_degree (R : Runs) (T : ℕ) :
    (annihilator T R).natDegree ≤ ∑ q ∈ R, q.2 :=
  (natDegree_prod_le _ _).trans (sum_le_sum fun _ _ => run_degree _ _ _)

theorem annihilator_dvd {R : Runs} (h : ∀ q ∈ R, outside D p q)
    (large : D+w ≤ T) {j : ℕ} (hj : j < w) :
    (denom R : ℤ) ∣ (annihilator T R).eval (j:ℤ) := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,annihilator,eval_prod,abs_prod]
  apply prod_dvd_prod_of_dvd
  intro q hq
  have e := (h q hq).1
  rw [run_left (by omega)]
  exact dvd_mul_right _ _

theorem annihilator_zero {R : Runs} {s : ℕ} (e : s ≤ T)
    (h : ∃ q ∈ R, q.1 ≤ s ∧ s < q.1+q.2) :
    (annihilator T R).eval ((T-s:ℕ):ℤ) = 0 := by
  obtain ⟨q,hq,u,v⟩ := h
  rw [annihilator,eval_prod]
  exact prod_eq_zero hq (run_vanish u v e)

theorem annihilator_loss {R : Runs} (h : ∀ q ∈ R, outside D p q)
    (hp : p ≤ D) (large : D ≤ T) (small : T ≤ M)
    (num : R.card ≤ m) (n v : ℕ)
    (e : (denom R : ℤ) * (2:ℤ)^(m*D.size+M.size+n) ∣
      (annihilator T R).eval ((T-p:ℕ):ℤ) * ↑(T.choose p * v)) :
    2^n ∣ v := by
  let f := fun q : ℕ × ℕ => (distance p q).choose q.2
  have price : Loss ((∏ q ∈ R, f q)*T.choose p) (m*D.size+M.size) := by
    apply Loss.mul _ (choose_loss (hp.trans large) small)
    apply Loss.mono _ (Nat.mul_le_mul_right D.size num)
    apply prod_loss
    intro q hq
    obtain ⟨a,b⟩ := distance_bounds hp (h q hq)
    exact choose_loss a b
  have a : ((annihilator T R).eval ((T-p:ℕ):ℤ)).natAbs = denom R * ∏ q ∈ R, f q := by
    rw [annihilator,eval_prod,abs_prod,denom,← prod_mul_distrib]
    exact prod_congr rfl (fun q hq => run_target hp large (h q hq))
  have z : 0 < denom R := prod_pos fun _ _ => Nat.factorial_pos _
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_mul,a,Int.natAbs_natCast,
    Int.natAbs_natCast,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide,
    mul_assoc (denom R),Nat.mul_dvd_mul_iff_left z,← mul_assoc] at e
  exact price n v e

end GraphCounts.BitLayer.Sparse
