import GraphCounts.SparseDiagonal

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t : ℕ} (z : Fin (D+1) → ℕ)

def budget (t : ℕ) (z : Fin (D+1) → ℕ) := ∑ i, (t-z i)

theorem diagonal_card (hz : ∀ i, z i ≤ t) :
    Nat.card (span (diagonal t z)) = 2^budget t z := by
  let A := (i : Fin (D+1)) → Fin (2^(t-z i))
  let m (a : A) : Vec D t := fun i => ↑((a i).val * 2^z i : ℕ)
  have val (a : A) (i : Fin (D+1)) : (m a i).val = (a i).val * 2^z i := by
    apply ZMod.val_natCast_of_lt
    have e := Nat.mul_lt_mul_of_pos_right (a i).isLt (Nat.two_pow_pos (z i))
    rwa [← pow_add,Nat.sub_add_cancel (hz i)] at e
  let f : A → span (diagonal t z) := fun a =>
    ⟨m a,diagonal_mem z _ (by intro i; rw [val]; exact dvd_mul_left _ _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      funext i
      have e : (m a i).val = (m b i).val :=
        congrArg (fun x : span (diagonal t z) => (x.val i).val) h
      rw [val,val] at e
      exact Fin.ext (Nat.mul_right_cancel (Nat.two_pow_pos _) e)
    · rintro ⟨y,hy⟩
      have lt (i : Fin (D+1)) : (y i).val / 2^z i < 2^(t-z i) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel (hz i)]
        exact ZMod.val_lt _
      let a : A := fun i => ⟨_,lt i⟩
      refine ⟨a,Subtype.ext ?_⟩
      funext i
      exact ZMod.val_injective _ ((val a i).trans (Nat.div_mul_cancel (diagonal_dvd z hz hy i)))
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  unfold A
  rw [Nat.card_pi]
  simp only [Nat.card_fin,budget,prod_pow_eq_pow_sum]

theorem exact_cost (hz : ∀ i, z i ≤ t) (start : ℕ) :
    reads (List.finRange (D+1)) (diagonal t z) (rows D t start) (t*(D+1)) =
      budget t z :=
  strip_cost List.mem_finRange _ start (diagonal_card z hz) _ le_rfl

end GraphCounts.BitLayer.Sparse
