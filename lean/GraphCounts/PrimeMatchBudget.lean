import GraphCounts.PrimeMatchTree

/-! With m = 8r letters and W = LH, a budget of 8192rWL
also allows the distortion factor 2^(floor(n^2/u)). -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


theorem match_budget {n u r W H L : ℕ} (p : 0 < r) (v : 0 < W) (l : 0 < L)
    (y : W = L*H) (b : 8192*r*W*L ≤ u) (z : u ≤ n) :
    ∃ q, 2*q*(8*r*W) ≤ n ∧ 2*r+4*(n^2/u)+1 ≤ q^2*H*(r+1) := by
  let V := 16*r*W
  let q := n/V
  let e := n^2/u
  have a : 0 < V := by unfold V; positivity
  have t : V ≤ u := by
    apply le_trans _ b
    apply le_trans _ (Nat.le_mul_of_pos_right _ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have c : 0 < q := Nat.div_pos (t.trans z) a
  have j : n ≤ 2*q*V := by
    have f := Nat.lt_mul_div_succ n a
    change n < V*(q+1) at f
    nlinarith [Nat.mul_le_mul_right V c]
  have cap : 8*e ≤ q^2*H*r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 1024*r*W*L by positivity)
    calc
      _ = (8192*r*W*L)*e := by ring
      _ ≤ u*e := Nat.mul_le_mul_right _ b
      _ ≤ n^2 := Nat.mul_div_le _ _
      _ ≤ (2*q*V)^2 := Nat.pow_le_pow_left j _
      _ = _ := by unfold V; rw [y]; ring
  have f : r ≤ e := by
    have g : r ≤ V := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
      (Nat.le_mul_of_pos_right _ v)
    exact (g.trans (t.trans z)).trans ((Nat.le_div_iff_mul_le (a.trans_le t)).mpr (by nlinarith))
  refine ⟨q,?_,?_⟩
  · rw [show 2*q*(8*r*W)=V*q by unfold V; ring]
    exact Nat.mul_div_le _ _
  · change 2*r+4*e+1 ≤ _
    nlinarith

theorem match_dyadic_cuts {n u k B j a w W : ℕ} {t : Contraction w}
    (l : 8 ≤ B) (c : 0 < k) (s : j + k + 13 ≤ a)
    (v : 2^(1+a+gridBits k B) ≤ u) (z : u ≤ n)
    (g : gridLoss k B + a ≤ gridBits k B)
    (all : ∀ x, 0 < x → x ≤ u → x ∈ leaves t)
    (rep : CutBudget (n^2/u) n u W t) :
    2^(2^j) ≤ W * (8*2^j*2^gridBits k B+1) := by
  let W := 2^gridBits k B
  have cap : W ≤ u := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    gridBits k B ≤ 1+a+gridBits k B)).trans v
  have y : W = 2^k*2^(gridBits k B-k) := by
    have f : k ≤ gridBits k B := by unfold gridBits; nlinarith
    rw [← pow_add,Nat.add_sub_of_le f]
  have b : 8192*2^j*W*2^k ≤ u := by
    apply le_trans _ v
    unfold W
    rw [show (8192:ℕ) = 2^13 by decide,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q,f,r⟩ := match_budget (by positivity) (by unfold W; positivity) (by positivity) y b z
  have h := dyadic_enough l g
  have m : 2*(8*2^j) ≤ 2^a := by
    rw [← mul_assoc,show (2:ℕ)*8=2^4 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have posV := Nat.zero_lt_of_lt h
  obtain ⟨x,hx⟩ := card_pos.mp posV
  let i : Fin k := ⟨0,c⟩
  have p : 0 < axisSum (dyadicAxes k B) :=
    lt_of_lt_of_le (card_pos.mpr ⟨x i,Fintype.mem_piFinset.mp hx i⟩)
      (single_le_sum (f := fun j => (dyadicAxes k B j).card)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  have d : 0 < 9*2^a*axisSum (dyadicAxes k B) := by positivity
  exact match_tree_cuts l cap f (by omega) r (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m)) h) all rep

theorem match_dyadic {n u k B j a w : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}
    (l : 8 ≤ B) (c : 0 < k) (s : j + k + 13 ≤ a)
    (v : 2^(1+a+gridBits k B) ≤ u) (z : u ≤ n)
    (g : gridLoss k B + a ≤ gridBits k B)
    (all : ∀ x, 0 < x → x ≤ n → x ∈ leaves t) (nd : (leaves t).Nodup)
    (rep : ApproxPartitions (n^2/u) n t out) :
    2^(2^j) ≤ w * (8*2^j*2^gridBits k B+1) := by
  exact match_dyadic_cuts l c s v z g (fun i a b => all i a (b.trans z)) (slice_budget nd rep)

end
end GraphCounts.BitLayer.OnePass.Cut
