import GraphCounts.ActiveInterval

/-! Factor a common binomial at the first live support. On the
resulting staggered bit plane, consecutive orders give an invertible
Pascal system. The coefficients need not come from a graph. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper Factored Triangle

def residue (d t h : ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  if i < t then x i else x i % 2^prec d t h i

def digit (d t h : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  bit (x (t+j)) (prec d t h (t+j))

def Low (d t h : ℕ) (x y : ℕ → ℕ) :=
  ∀ i < d, residue d t h x i = residue d t h y i

def Same (d N h : ℕ) (x y : ℕ → ℕ) :=
  bit (evaluate d N x) h = bit (evaluate d N y) h

variable {d t w h N : ℕ} {x y : ℕ → ℕ}

theorem predict (a : t < d) (b : 2*d ≤ N) (h : ℕ) (x : ℕ → ℕ) :
    let m := 2^(h+shift N (col d t))
    evaluate d N x ≡ evaluate d N (residue d t h x) +
      m * binEval (digit d t h x) (d-t-1) (N-col d t) [MOD m*2] := by
  dsimp only
  have decomp (f : ℕ → ℕ) : evaluate d N f =
      (∑ i ∈ range t, N.choose (col d i)*f i) +
      ∑ j ∈ range (d-t), N.choose (col d (t+j))*f (t+j) := by
    unfold evaluate
    rw [← Nat.choose_eq_fast_choose,← sum_range_add,Nat.add_sub_of_le a.le]
  rw [decomp,decomp,add_assoc,binEval,show d-t-1+1 = d-t by omega,mul_sum,← sum_add_distrib]
  apply Nat.ModEq.add
  · apply sum_cong
    intro i hi
    rw [residue,if_pos hi]
  · apply sum_cong
    intro i hi
    rw [residue,if_neg (by omega),prec,digit,prec,show col d (t+i) = col d t+i by unfold col; omega]
    exact term (by unfold col; omega) (by unfold col; omega) _ _

theorem truncate {f : ℕ → ℕ} (a : 0 < w) (b : t+w ≤ d)
    (q : ∀ j, w ≤ j → t+j < d → f j = 0) (n : ℕ) :
    binEval f (d-t-1) n = binEval f (w-1) n := by
  rw [binEval,binEval,show d-t-1+1 = d-t by omega,show w-1+1 = w by omega]
  symm
  apply sum_subset (range_mono (by omega))
  intro j hj ne
  rw [q j (by simpa using ne) (by have := mem_range.mp hj; omega),mul_zero]

def Quiet (d t w h : ℕ) (x : ℕ → ℕ) :=
  ∀ j, w ≤ j → t+j < d → digit d t h x j = 0

theorem compare_row (a : 0 < w) (b : t+w ≤ d) (c : 2*d ≤ N)
    (l : Low d t h x y) (u : Quiet d t w h x) (v : Quiet d t w h y)
    (p : Same d N (h+shift N (col d t)) x y) :
    binEval (digit d t h x) (w-1) (N-col d t) ≡
      binEval (digit d t h y) (w-1) (N-col d t) [MOD 2] := by
  have e := corrected_bit (predict (show t < d by omega) c h x)
  have f := corrected_bit (predict (show t < d by omega) c h y)
  have g : evaluate d N (residue d t h x) = evaluate d N (residue d t h y) :=
    sum_congr rfl (fun j hj => by rw [l j (mem_range.mp hj)])
  unfold Same at p
  rw [truncate a b u,p,g] at e
  rw [truncate a b v] at f
  exact e.symm.trans f

theorem next_low
    (l : Low d t h x y) (u : Quiet d t w h x) (v : Quiet d t w h y)
    (p : ∀ j < w, digit d t h x j ≡ digit d t h y j [MOD 2]) :
    Low d t (h+1) x y := by
  intro i hi
  have g := l i hi
  by_cases e : i < t
  · simpa only [residue,if_pos e] using
      (show x i = y i by simpa only [residue,if_pos e] using g)
  have f : digit d t h x (i-t) ≡ digit d t h y (i-t) [MOD 2] := by
    by_cases z : i-t < w
    · exact p _ z
    rw [u _ (by omega) (by omega),v _ (by omega) (by omega)]
  unfold digit Nat.ModEq bit at f
  simp only [Nat.add_sub_of_le (by omega : t ≤ i),Nat.mod_mod] at f
  rw [residue,residue,if_neg e,if_neg e] at g ⊢
  rw [show prec d t (h+1) i = prec d t h i+1 by unfold prec; omega,
    ← join_bit,← join_bit,g]
  unfold bit
  rw [f]

theorem consecutive {M : ℕ} (a : 0 < w) (b : t+w ≤ d) (c : 2*d ≤ M)
    (l : Low d t h x y) (u : Quiet d t w h x) (v : Quiet d t w h y)
    (p : ∀ j < w, Same d (M+j) (h+shift (M+j) (col d t)) x y) :
    Low d t (h+1) x y := by
  let f := fun j => binEval (digit d t h x) (w-1) (M-col d t+j)
  have g (j : ℕ) (hj : j ≤ w-1) :
      f j ≡ binEval (digit d t h y) (w-1) (M-col d t+j) [MOD 2] := by
    have r := compare_row a b (by omega : 2*d ≤ M+j) l u v (p j (by omega))
    rw [show M+j-col d t = M-col d t+j by unfold col; omega] at r
    exact r
  apply next_low l u v
  intro j hj
  have z := recover_ok (by decide : 0 < 2) g j (by omega)
  unfold f at z
  rw [recover_ok (by decide : 0 < 2) (c := digit d t h x) (fun _ _ => Nat.ModEq.refl _) j (by omega)] at z
  exact z

end GraphCounts.BitLayer.Compact
