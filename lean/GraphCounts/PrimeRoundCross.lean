import GraphCounts.PrimeRoundCharge

/-! At one cut the coarser rounding on the right is paid for by
the smaller total divisor mass on the left. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {S g p Q u : ℕ} {l r : SplitTree}

theorem bilinear_error {A B : ℕ} {X Y U V : Point S}
    (a : ∀ i, U i ≤ X i ∧ Q*X i ≤ Q*U i+A)
    (b : ∀ i, V i ≤ Y i ∧ Q*Y i ≤ Q*V i+B) :
    bilinearCost g U V ≤ bilinearCost g X Y ∧
    Q*bilinearCost g X Y ≤ Q*bilinearCost g U V + A*(g*phiCharge Y) + B*(g*phiCharge X) := by
  constructor
  · apply Nat.mul_le_mul_left
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
      (Nat.mul_le_mul (a i).1 (b i).1)
  · simp only [bilinearCost,phiCharge,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have e : Q*(X i*Y i) ≤ Q*(U i*V i) + A*Y i + B*X i := by
      nlinarith only [Nat.mul_le_mul_right (Y i) (a i).2,
        Nat.mul_le_mul_left (U i) (b i).2,Nat.mul_le_mul_left B (a i).1]
    nlinarith only [Nat.mul_le_mul_left (g*(i.val+1).totient) e]

def approxCross (S u Q g p : ℕ) (x : ℕ → ℕ) (l r : SplitTree) :=
  bilinearCost g (lowVector S x u Q 1 (highPart g p) l)
    (lowVector S x u Q p (lowPart g) r)

theorem cross_error (x : ℕ → ℕ) (v : 0 < u) (Q : ℕ) (h : 0 < p)
    (a : ∀ i ∈ labels l, HighAt S g p i) (b : ∀ i ∈ labels r, LowAt S g p i) :
    approxCross S u Q g p x l r ≤ G (expandAt x l) (expandAt x r) ∧
    Q*G (expandAt x l) (expandAt x r) ≤ Q*approxCross S u Q g p x l r +
      (levels l + levels r) * nodeMass x u l * nodeMass x u r := by
  have c := raw_charge (t := l) (fun i hi => high_fit h (a i hi)) x v
  have d := raw_charge (t := r) (fun i hi => low_fit (b i hi)) x v
  rw [raw_cross x a b]
  have y := bilinear_error (g := g)
    (X := rawVector S x (highPart g p) l) (U := lowVector S x u Q 1 (highPart g p) l)
    (Y := rawVector S x (lowPart g) r) (V := lowVector S x u Q p (lowPart g) r)
    (fun i => approx_bounds x u Q 1 (divisorInput (highPart g p) (i.val+1)) l)
    (fun i => approx_bounds x u Q p (divisorInput (lowPart g) (i.val+1)) r)
  refine ⟨y.1,y.2.trans ?_⟩
  unfold approxCross
  nlinarith only [Nat.mul_le_mul_left (levels r * nodeMass x u r) c,
    Nat.mul_le_mul_left (levels l * nodeMass x u l) d]

end
end GraphCounts.BitLayer.OnePass.Cut
