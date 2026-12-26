import GraphCounts.PrimeResidueKeys

/-! A projected assignment is a product of local zero-one tests.
The common scale is placed at length one. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

def keyBit (n q : ℕ) (K : ℕ → ℕ) (i y : ℕ) : ℚ :=
  if y*i ≤ n ∧ K i = (if q ∣ i then 0 else y) then 1 else 0

theorem key_test (u : OnMenu n L) (K : ↥(residueKeys n q)) :
    (∏ i ∈ Icc 1 n, keyBit n q K.val i (L.count i)) =
      if withinBox n L ∧ K.val = residueKey q L then 1 else 0 := by
  split
  next h =>
    apply prod_eq_one
    intro i w
    exact if_pos ⟨h.1 i w,congrFun h.2 i⟩
  next h =>
    have y : ∃ i ∈ Icc 1 n, ¬(L.count i*i ≤ n ∧ K.val i = residueKey q L i) := by
      by_contra! g
      apply h
      refine ⟨fun i w => (g i w).1,?_⟩
      funext i
      by_cases v : i ∈ Icc 1 n
      · exact (g i v).2
      obtain ⟨p,_,e⟩ := mem_image.mp K.property
      rw [← e,residueKey,residueKey,menu_zero u v,menu_zero (parts_menu p) v]
    obtain ⟨i,w,b⟩ := y
    exact prod_eq_zero w (if_neg b)

theorem one_projection (u : OnMenu n L) (q : ℕ) :
    (∑ K : ↥(residueKeys n q), ∏ i ∈ Icc 1 n, keyBit n q K.val i (L.count i)) =
      if passesKey n q L then 1 else 0 := by
  simp only [key_test u]
  split
  next t =>
    let z : ↥(residueKeys n q) := ⟨residueKey q L,t.2⟩
    rw [Fintype.sum_eq_single z]
    · exact if_pos ⟨t.1,rfl⟩
    · exact fun k ne => if_neg (fun g => ne (Subtype.ext g.2))
  next t =>
    apply sum_eq_zero
    intro k _
    apply if_neg
    intro g
    exact t ⟨g.1,by rw [← g.2]; exact k.property⟩

abbrev ProjectionIndex (n : ℕ) (P : Finset ℕ) := Σ q : ↥P, ↥(residueKeys n q.val)

def projectionFactor (n : ℕ) (P : Finset ℕ) (t : ProjectionIndex n P) (i y : ℕ) : ℚ :=
  (if i = 1 then 1/(P.card:ℚ) else 1) * keyBit n t.1.val t.2.val i y

theorem projection_nonneg (t : ProjectionIndex n P) (i y : ℕ) :
    0 ≤ projectionFactor n P t i y := by
  unfold projectionFactor keyBit
  split_ifs <;> positivity

theorem projection_sum (v : 0 < n) (u : OnMenu n L) (P : Finset ℕ) :
    (∑ t : ProjectionIndex n P, ∏ i ∈ Icc 1 n, projectionFactor n P t i (L.count i)) =
      ((passed P n L).card:ℚ)/P.card := by
  rw [Fintype.sum_sigma]
  simp only [projectionFactor,prod_mul_distrib,prod_ite_eq',
    if_pos (show 1 ∈ Icc 1 n from mem_Icc.mpr ⟨le_rfl,v⟩),← mul_sum,one_projection u]
  rw [← sum_subtype P (fun _ => Iff.rfl) (fun q => if passesKey n q L then (1:ℚ) else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,passed]
  ring

end
end GraphCounts.BitLayer.OnePass.Cut
