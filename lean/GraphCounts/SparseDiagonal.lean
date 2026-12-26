import GraphCounts.SparseStrip

/-! The initial subgroup is a product of independent residue classes.
A column with z i = t is fixed and contributes zero bits. -/
namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t : ℕ} (z : Fin (D+1) → ℕ)

def diagonal (t : ℕ) (z : Fin (D+1) → ℕ) (i : Fin (D+1)) : Vec D t :=
  fun k => if k = i then ↑(2^(z i) : ℕ) else 0

def project (i : Fin (D+1)) (h : z i ≤ t) : Vec D t →+ RingAt (z i) :=
  (ZMod.castHom (Nat.pow_dvd_pow 2 h) (RingAt (z i))).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom _ i)

theorem project_zero (i : Fin (D+1)) (h : z i ≤ t) (y : Vec D t) :
    project z i h y = 0 ↔ 2^z i ∣ (y i).val := by
  change ZMod.castHom (Nat.pow_dvd_pow 2 h) (RingAt (z i)) (y i) = 0 ↔ _
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]

theorem diagonal_mem (y : Vec D t) (h : ∀ i, 2^z i ∣ (y i).val) :
    y ∈ span (diagonal t z) := by
  let n := fun i => (y i).val / 2^z i
  have u : y = ∑ i, n i • diagonal t z i := by
    funext i
    rw [sum_apply,sum_eq_single i]
    · rw [Pi.smul_apply,diagonal,if_pos rfl,nsmul_eq_mul,← Nat.cast_mul,
        Nat.div_mul_cancel (h i),ZMod.natCast_zmod_val]
    · intro j _ ne
      rw [Pi.smul_apply,diagonal,if_neg (Ne.symm ne),smul_zero]
    · simp
  exact u.symm ▸ (span (diagonal t z)).sum_mem
    (fun i _ => (span _).nsmul_mem (generated _ i) (n i))

theorem diagonal_dvd (hz : ∀ i, z i ≤ t) {y : Vec D t}
    (hy : y ∈ span (diagonal t z)) (i : Fin (D+1)) : 2^z i ∣ (y i).val := by
  have le : span (diagonal t z) ≤ (project z i (hz i)).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    change project z i (hz i) (diagonal t z j) = 0
    rw [project_zero,diagonal]
    split
    · next e =>
      subst j
      rw [ZMod.val_natCast,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (hz i))]
    · rw [ZMod.val_zero]; exact dvd_zero _
  exact (project_zero z i (hz i) y).mp (le hy)

end GraphCounts.BitLayer.Sparse
