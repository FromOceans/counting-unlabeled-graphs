import GraphCounts.FactoredSchedule

/-! Correct the carry using the known low quotient residue. The
bit index itself does not depend on the earlier answers. -/
namespace GraphCounts.BitLayer.Factored

theorem sample_bounds {d h j : ℕ} (a : h < rounds d) (b : j < d) :
    64*(d+1)^2 ≤ sample d h j ∧ sample d h j+1 ≤ 2^(5*(d+1)) := by
  have t : sample d h j ≤ order d h j :=
    Nat.add_le_add_right (Nat.add_le_add (start_hi d) (Nat.mul_le_mul_left _ (by omega))) _
  exact ⟨(start_lo d).trans (interval a b).1,
    (Nat.succ_le_succ t).trans (order_width (by omega) (a.trans_le (rounds_le d)) (by omega))⟩

theorem sample_product {d n h : ℕ} (hd : 1 ≤ d) (a : h < rounds d)
    (l : 64*(d+1)^2 ≤ n) (u : n+1 ≤ 2^(5*(d+1))) :
    bit (n.factorial * GraphCounts.a n) (position n d h) =
      bit (n.choose (d+1) * binEval (quotient d) (d-1) (n-(d+1))) (shift n (d+1)+h) := by
  have s : shift n (d+1) ≤ 5*(d+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (shift_bound (by nlinarith) (by nlinarith)).trans (Nat.le_of_succ_le u)
  have v : shift n (d+1)+h < precision d := by unfold precision; omega
  have w : d.choose 2 + (shift n (d+1)+h) < n := by
    have e := a.trans_le (rounds_le d)
    unfold height at e
    nlinarith [two_choose d]
  have e := low_bit (n.factorial * GraphCounts.a n / 2^cut n d) w
  rw [sample_wide hd l u,← Short.eval_eq] at e
  have t : skip d = d.choose 2+d := by rw [skip,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
  have y : bit (n.factorial * GraphCounts.a n) (position n d h) =
      bit (2^d * binEval (Short.reduced d) (2*d) n) (shift n (d+1)+h) := by
    unfold position bit
    unfold bit at e
    rw [t,pow_add 2 (d.choose 2) d,Nat.mul_assoc,pow_add 2 (d.choose 2),
      Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),Nat.div_div_eq_div_mul,← pow_add,← pow_add] at e
    exact e.symm
  have q := product_eval hd (show 2*d ≤ n by nlinarith)
  rw [y,← low_bit _ v,← low_bit (n.choose _ * _) v,show _ % 2^precision d = _ from q]

theorem corrected {d h j : ℕ} (a : h < rounds d) (b : j < d) :
    let n := sample d h j
    let v := binEval (quotient d) (d-1) (offset d h+j)
    correct (query n) (bit (n.choose (d+1) * (v%2^h)) (shift n (d+1)+h)) = bit v h := by
  obtain ⟨l,u⟩ := sample_bounds a b
  dsimp only
  rw [query,index_eq a b,sample_product (by omega) a l u,offset_eq]
  obtain ⟨f,e,g⟩ := split_choose (show 0 < sample d h j by nlinarith)
    (show d+1 ≤ sample d h j by nlinarith)
  exact correct_bit f e g _ _

end GraphCounts.BitLayer.Factored
