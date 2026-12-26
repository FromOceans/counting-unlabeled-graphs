import GraphCounts.PrimeProductScale
import GraphCounts.PrimeException

/-! A binary hierarchy with one cycle length per leaf. A split stores
the product of the common prefix and the first prime of the high side. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


inductive SplitTree where
  | tip (i : ℕ)
  | fork (g p : ℕ) (l r : SplitTree)

def labels : SplitTree → List ℕ
  | .tip i => [i]
  | .fork _ _ l r => labels l ++ labels r

def levels : SplitTree → ℕ
  | .tip _ => 1
  | .fork _ _ l r => max (levels l) (levels r) + 1

def expandAt (x : ℕ → ℕ) : SplitTree → List ℕ
  | .tip i => List.replicate (x i) i
  | .fork _ _ l r => expandAt x l ++ expandAt x r

def upUnit (u a : ℕ) := ((a+u-1)/u)*u

def nodeMass (x : ℕ → ℕ) (u : ℕ) : SplitTree → ℕ
  | .tip i => upUnit u (i*x i)
  | .fork _ _ l r => nodeMass x u l + nodeMass x u r

def stepSize (Q c B : ℕ) := max 1 (c*B/Q)
def downStep (Q c B a : ℕ) := a / stepSize Q c B * stepSize Q c B

def approxCount (x : ℕ → ℕ) (u Q c : ℕ) (f : ℕ → ℕ) : SplitTree → ℕ
  | .tip i => downStep Q c (nodeMass x u (.tip i)) (x i*f i)
  | .fork g p l r => downStep Q c (nodeMass x u (.fork g p l r))
      (approxCount x u Q c f l + approxCount x u Q c f r)

theorem unit_bounds (a : ℕ) {u : ℕ} (v : 0 < u) :
    a ≤ upUnit u a ∧ upUnit u a ≤ a+(u-1) ∧ u ∣ upUnit u a := by
  have l := Nat.mul_div_le (a+u-1) u
  have t := Nat.lt_mul_div_succ (a+u-1) v
  rw [mul_add,mul_one] at t
  unfold upUnit
  rw [mul_comm]
  exact ⟨by omega,by omega,dvd_mul_right _ _⟩

theorem node_bounds (x : ℕ → ℕ) {u : ℕ} (v : 0 < u) (t : SplitTree) :
    (expandAt x t).sum ≤ nodeMass x u t ∧
    nodeMass x u t ≤ (expandAt x t).sum+(labels t).length*(u-1) ∧
    u ∣ nodeMass x u t := by
  induction t with
  | tip i =>
    simpa [expandAt,nodeMass,labels,mul_comm] using unit_bounds (i*x i) v
  | fork g p l r a b =>
    rw [expandAt,List.sum_append,nodeMass,labels,List.length_append,add_mul]
    exact ⟨by omega,by omega,dvd_add a.2.2 b.2.2⟩

theorem down_bounds (Q c B a : ℕ) :
    downStep Q c B a ≤ a ∧ Q*a ≤ Q*downStep Q c B a+c*B := by
  let s := stepSize Q c B
  have v : 0 < s := by unfold s stepSize; omega
  have eq := Nat.mod_add_div a s
  have p := Nat.mod_lt a v
  have l : Q*(a%s) ≤ c*B := by
    by_cases h : s = 1
    · rw [h,Nat.mod_one,mul_zero]; exact Nat.zero_le _
    have z : s = c*B/Q := by unfold s stepSize at *; omega
    exact (Nat.mul_le_mul_left Q (p.le.trans_eq z)).trans (Nat.mul_div_le _ _)
  change a/s*s ≤ a ∧ Q*a ≤ Q*(a/s*s)+c*B
  rw [mul_comm (a/s)]
  exact ⟨Nat.mul_div_le _ _,by nlinarith only [l,congrArg (Q*·) eq]⟩

theorem expand_support (x : ℕ → ℕ) (t : SplitTree) :
    ∀ i ∈ expandAt x t, i ∈ labels t := by
  induction t with
  | tip i =>
    intro j hj
    simp [labels,(List.mem_replicate.mp hj).2]
  | fork g p l r a b =>
    intro i hi
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (a i) (b i))

def rawCount (x : ℕ → ℕ) (f : ℕ → ℕ) (t : SplitTree) :=
  ((expandAt x t).map f).sum

theorem approx_bounds (x : ℕ → ℕ) (u Q c : ℕ) (f : ℕ → ℕ) (t : SplitTree) :
    approxCount x u Q c f t ≤ rawCount x f t ∧
    Q*rawCount x f t ≤ Q*approxCount x u Q c f t + levels t*(c*nodeMass x u t) := by
  induction t with
  | tip i =>
    simpa [approxCount,rawCount,expandAt,levels] using
      down_bounds Q c (nodeMass x u (.tip i)) (x i*f i)
  | fork g p l r a b =>
    have v := down_bounds Q c (nodeMass x u (.fork g p l r))
      (approxCount x u Q c f l + approxCount x u Q c f r)
    have z : rawCount x f (.fork g p l r) = rawCount x f l + rawCount x f r := by
      simp [rawCount,expandAt]
    rw [z,approxCount,levels]
    refine ⟨v.1.trans (Nat.add_le_add a.1 b.1),?_⟩
    have y := Nat.mul_le_mul_right (c*nodeMass x u l) (le_max_left (levels l) (levels r))
    have w := Nat.mul_le_mul_right (c*nodeMass x u r) (le_max_right (levels l) (levels r))
    rw [nodeMass] at v ⊢
    nlinarith only [y,w,a.2,b.2,v.2]

end
end GraphCounts.BitLayer.OnePass.Cut
