import GraphCounts.PrimeCodeGap

/-! Select codewords within the alphabet of paired residual lengths. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {n a b W r e w : ℕ} {P J : List ℕ} {T : Finset ℕ}

theorem coded_pack (d : P.Disjoint J) (o : 1 ∈ J) (u : 0 < a) (v : 0 < b)
    (c : Nat.Coprime a b) (l : 2*T.card*W ≤ n)
    (h : ∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W)
    (big : ∀ t ∈ T, 2*T.card+4*T.card+1 ≤ t.totient)
    (size : 5*r ≤ T.card)
    (x : SmallCut (T.card*r) n P J w) : 2^r ≤ w := by
  obtain ⟨S,sub,count,dist⟩ := parity_pack (fun i hi => (h i hi).1) size
  have p := subset_paired d o u v c l h
  have q : Paired n a b P J S :=
    ⟨u,v,c,o,d,fun R y => p.budget R (sub y),fun R y => p.alphabet R (sub y)⟩
  have bound (i : ℕ) (hi : i ∈ T) : i ≤ n := by
    have z := (h i hi).2.2.2.2.2.1
    have f := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    exact (Nat.le_mul_of_pos_left _ u).trans (z.trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*T.card)).trans l))
  rw [← count]
  apply separated_pair q count.le _ x
  intro R y U z lim cap ne
  exact coded_gap lim cap size bound big (dist R y U z ne)

def Tradeoff (m e E r : ℕ) := (E = e ∧ r = m) ∨ (e = m ∧ E = m*r ∧ 5*r ≤ m)

end
end GraphCounts.BitLayer.OnePass.Cut
