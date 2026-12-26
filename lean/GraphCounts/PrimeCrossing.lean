import GraphCounts.PrimeBlockRank

/-! The left and right lengths assigned to a residual part need not
use the same multiplier throughout the alphabet. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

def shortSafe (x : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ 3 → Nat.gcd x j = 1

structure Crossing (P J : List ℕ) (T : Finset ℕ) (A B : ℕ → ℕ) : Prop where
  disj : P.Disjoint J
  pos : ∀ i ∈ T, 0 < i
  left : ∀ i ∈ T, 0 < A i ∧ A i ∈ P ∧ shortSafe (A i)
  right : ∀ i ∈ T, 0 < B i ∧ B i ∈ J ∧ shortSafe (B i)
  parity : ∀ i ∈ T, 2 ∣ A i + B i
  gcd : ∀ i ∈ T, ∀ j ∈ T, Nat.gcd (A i) (B j) = Nat.gcd i j

variable {P J : List ℕ} {T : Finset ℕ} {A B : ℕ → ℕ}

theorem cross_swap (h : Crossing P J T A B) : Crossing J P T B A := by
  refine ⟨h.disj.symm,h.pos,h.right,h.left,?_,?_⟩
  · intro i hi
    rw [add_comm]
    exact h.parity i hi
  · intro i hi j hj
    rw [Nat.gcd_comm,h.gcd j hj i hi,Nat.gcd_comm]

def scaled (A : ℕ → ℕ) (R : Histogram) := R.toList.map A

theorem cross_parity (h : Crossing P J T A B) (L : List ℕ) (l : ∀ i ∈ L, i ∈ T) :
    2 ∣ (L.map A).sum + (L.map B).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp l
    simp only [List.map_cons,List.sum_cons]
    rw [add_add_add_comm]
    exact dvd_add (h.parity i u) (ih v)

theorem cross_energy (h : Crossing P J T A B) (R U : Histogram)
    (l : ∀ i ∈ R.toList, i ∈ T) (r : ∀ i ∈ U.toList, i ∈ T) :
    G (scaled A R) (scaled B U) = G R.toList U.toList := by
  unfold G F scaled
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun j hj => h.gcd i (l i hi) j (r j hj)

theorem short_contribution (h : Crossing P J T A B) (R : Histogram)
    (l : ∀ i ∈ R.toList, i ∈ T) (D : List ℕ) (d : ∀ j ∈ D, 1 ≤ j ∧ j ≤ 3) :
    G D (scaled A R) = D.length*R.card := by
  have e : D.map (fun i => F i (scaled A R)) = D.map (fun _ => R.card) := by
    apply List.map_congr_left
    intro i hi
    have a : (scaled A R).map (Nat.gcd i) = R.toList.map (fun _ => 1) := by
      rw [scaled,List.map_map]
      apply List.map_congr_left
      intro j hj
      exact (Nat.gcd_comm i (A j)).trans
        ((h.left j (l j hj)).2.2 i (d i hi).1 (d i hi).2)
    simp [F,a]
  rw [G,e]
  simp

end
end GraphCounts.BitLayer.OnePass.Cut
