import GraphCounts.PrimeRoundCross

/-! Rounding errors for the whole hierarchy. The quadratic potential
charges each ordered pair only once, at its lowest common ancestor. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def Admissible (S : ℕ) : SplitTree → Prop
  | .tip i => 0 < i ∧ i ≤ S
  | .fork g p l r => 0 < g ∧ 0 < p ∧
      (∀ i ∈ labels l, HighAt S g p i) ∧ (∀ i ∈ labels r, LowAt S g p i) ∧
      Admissible S l ∧ Admissible S r

def approxEnergy (S u Q : ℕ) (x : ℕ → ℕ) : SplitTree → ℕ
  | .tip i => energy (List.replicate (x i) i)
  | .fork g p l r => approxEnergy S u Q x l + approxEnergy S u Q x r +
      approxCross S u Q g p x l r

variable {S n u : ℕ} {t : SplitTree} {x : ℕ → ℕ}

theorem levels_pos (t : SplitTree) : 0 < levels t := by cases t <;> simp [levels]

theorem tree_round (h : Admissible S t) (x : ℕ → ℕ) (v : 0 < u) (Q : ℕ) :
    approxEnergy S u Q x t ≤ energy (expandAt x t) ∧
    Q*energy (expandAt x t) ≤ Q*approxEnergy S u Q x t + levels t * nodeMass x u t ^ 2 := by
  induction t with
  | tip i =>
    rw [approxEnergy,expandAt]
    exact ⟨le_rfl,Nat.le_add_right _ _⟩
  | fork g p l r il ir =>
    obtain ⟨_,b,y,z,left,right⟩ := h
    obtain ⟨a,c⟩ := il left
    obtain ⟨d,f⟩ := ir right
    obtain ⟨e,j⟩ := cross_error x v Q b y z
    rw [approxEnergy,expandAt,energy_join,nodeMass]
    refine ⟨Nat.add_le_add (Nat.add_le_add a d) e,?_⟩
    let H := levels (.fork g p l r)
    have s : levels l ≤ H := by unfold H; rw [levels]; omega
    have k : levels r ≤ H := by unfold H; rw [levels]; omega
    have m := Nat.mul_le_mul_right (nodeMass x u l ^ 2) s
    have o := Nat.mul_le_mul_right (nodeMass x u r ^ 2) k
    have w := Nat.mul_le_mul_right (nodeMass x u l * nodeMass x u r) (Nat.add_le_add s k)
    unfold H at m o w
    nlinarith only [c,f,j,m,o,w]

def massUnit (n S : ℕ) := max 1 (n/S)

theorem root_mass (l : (labels t).length ≤ S) (h : (expandAt x t).sum ≤ n) :
    nodeMass x (massUnit n S) t ≤ 2*n := by
  have v : 0 < massUnit n S := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  apply (node_bounds x v t).2.1.trans
  have z : massUnit n S-1 ≤ n/S := by unfold massUnit; generalize n/S = j; omega
  have y := (Nat.mul_le_mul l z).trans (Nat.mul_div_le n S)
  omega

def estimateAt (n u : ℕ) (x : ℕ → ℕ) (t : SplitTree) :=
  approxEnergy (2*u) (massUnit n (2*u)) (32*levels t*u) x t

theorem retained_error (h : Admissible (2*u) t) (l : (labels t).length ≤ 2*u)
    (s : (expandAt x t).sum ≤ n) :
    estimateAt n u x t ≤ energy (expandAt x t) ∧
    8*u*energy (expandAt x t) ≤ 8*u*estimateAt n u x t + n^2 := by
  have v : 0 < massUnit n (2*u) := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  obtain ⟨a,b⟩ := tree_round h x v (32*levels t*u)
  refine ⟨a,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*levels t from Nat.mul_pos (by decide) (levels_pos t))
  unfold estimateAt
  nlinarith only [b,Nat.mul_le_mul_left (levels t) (Nat.pow_le_pow_left (root_mass l s) 2)]

end
end GraphCounts.BitLayer.OnePass.Cut
