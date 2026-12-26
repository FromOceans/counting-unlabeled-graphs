import GraphCounts.PrimeResidueAverage

/-! Bound the number of distinct projections by a finite Euler
product with every multiple of q removed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

def keyChoice (n q i : ℕ) : Finset ℕ :=
  if q ∣ i then {0} else range (n/i+1)

theorem key_choice (K : ↥(residueKeys n q)) (i : ℕ) (w : i ∈ Icc 1 n) :
    K.val i ∈ keyChoice n q i := by
  obtain ⟨p,_,e⟩ := mem_image.mp K.property
  rw [← e,residueKey,keyChoice]
  split
  · simp
  · exact menu_count_bound (parts_menu p) (by rw [Multiset.sum_toList,p.parts_sum]) w

theorem key_vanish (K : ↥(residueKeys n q)) (i : ℕ) (w : i ∉ Icc 1 n) :
    K.val i = 0 := by
  obtain ⟨p,_,e⟩ := mem_image.mp K.property
  rw [← e,residueKey,menu_zero (parts_menu p) w]
  simp

theorem key_mass (K : ↥(residueKeys n q)) :
    ∑ i ∈ Icc 1 n, K.val i*i ≤ n := by
  obtain ⟨p,_,e⟩ := mem_image.mp K.property
  rw [← e]
  apply le_trans _ (parts_mass p).le
  apply sum_le_sum
  intro i _
  unfold residueKey
  split <;> simp

theorem key_finite_bound (n q : ℕ) {z : ℝ} (a : 0 ≤ z) (b : z ≤ 1) :
    ((residueKeys n q).card:ℝ)*z^n ≤
      ∏ i ∈ Icc 1 n, ∑ y ∈ keyChoice n q i, z^(y*i) := by
  let D := Icc 1 n
  let I := (i : ℕ) → i ∈ D → ℕ
  let val : ↥(residueKeys n q) → I := fun K i _ => K.val i
  have u : Function.Injective val := by
    intro K J e
    apply Subtype.ext
    funext i
    by_cases w : i ∈ Icc 1 n
    · exact congrFun (congrFun e i) w
    · rw [key_vanish K i w,key_vanish J i w]
  have t : univ.image val ⊆ D.pi (keyChoice n q) := by
    intro f h
    obtain ⟨K,_,rfl⟩ := mem_image.mp h
    exact mem_pi.mpr fun i w => key_choice K i w
  rw [prod_sum (Icc 1 n) (keyChoice n q) (fun i y => z^(y*i))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg t (fun _ _ _ =>
    prod_nonneg fun _ _ => by positivity))
  rw [sum_image u.injOn,show ((residueKeys n q).card:ℝ)*z^n =
    ∑ _ : ↥(residueKeys n q), z^n by simp]
  apply sum_le_sum
  intro K _
  change z^n ≤ ∏ i ∈ D.attach, z^(K.val i.val * i.val)
  rw [prod_attach D (fun i => z^(K.val i * i)),prod_pow_eq_pow_sum]
  exact pow_le_pow_of_le_one a b (key_mass K)

end
end GraphCounts.BitLayer.OnePass.Cut
