import GraphCounts.PrimeShiftBlock

/-! Glue factors at complementary weights. Only one block is tested
at a time, so blocks may reuse the same coordinates. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {P J : List ℕ} {e m n w q : ℕ}

abbrev ExactWeight (m : ℕ) (P : List ℕ) (s : ℕ) :=
  {i : ↥(available m P) // i.val.sum = s}

theorem exact_info {s : ℕ} (i : ExactWeight m P s) :
    Supported P i.val.val.toList ∧ i.val.val.toList.sum = s := by
  exact ⟨fun x hx => (available_iff.mp i.val.property).2 x (Multiset.mem_toList.mp hx),
    by simpa using i.property⟩

theorem shift_slice (x : SmallCut e n P J w) (d : P.Disjoint J) (v : 0 < q)
    (p : Shifts P J m n q) : Slice e m P J (w/q) := by
  have z (s : ℕ) :
      ∃ U : ExactWeight m P s → Fin (w/q) → ℚ,
      ∃ V : ExactWeight m J (m-s) → Fin (w/q) → ℚ, ∀ i j,
        Near e (flat m P J i.val j.val) (∑ k, U i k * V j k) := by
    by_cases y : s ≤ m
    · exact translated_block x d v p
        (fun i : ExactWeight m P s => i.val.val.toList)
        (fun j : ExactWeight m J (m-s) => j.val.val.toList)
        exact_info exact_info (Nat.add_sub_of_le y)
    · refine ⟨0,0,?_⟩
      intro i
      exact False.elim (y (i.property ▸ (available_iff.mp i.val.property).1))
  choose U V h using z
  let A : Matrix ↥(available m P) (Fin (w/q)) ℚ :=
    Matrix.of fun i k => U i.val.sum ⟨i,rfl⟩ k
  have mate (j : ↥(available m J)) : j.val.sum = m-(m-j.val.sum) := by
    have := (available_iff.mp j.property).1
    omega
  let B : Matrix (Fin (w/q)) ↥(available m J) ℚ :=
    Matrix.of fun k j => V (m-j.val.sum) ⟨j,mate j⟩ k
  refine ⟨A*B,by simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width,?_⟩
  intro i j sum
  have e' : m-j.val.sum = i.val.sum := by omega
  have e'' : j.val.sum = m-i.val.sum := by omega
  have t (k) : B k j = V i.val.sum ⟨j,e''⟩ k := by
    simp only [B,Matrix.of_apply]
    generalize_proofs a b
    revert a
    rw [e']
    exact fun _ => rfl
  rw [Matrix.mul_apply]
  simp only [t]
  exact h i.val.sum ⟨i,rfl⟩ ⟨j,e''⟩

theorem shift_ones {i : ℕ} (x : SmallCut e n P J w) (d : P.Disjoint J)
    (a : i ∈ P) (b : 1 ∈ J) (y : 0 < i) (v : 0 < q)
    (z : m+(q-1)*i ≤ n) : Slice e m P J (w/q) := by
  apply shift_slice x d v
  refine ⟨fun k => List.replicate k.val i,fun k => List.replicate (n-m-k.val*i) 1,
    ?_,?_,?_,?_⟩
  · intro k j h; rw [(List.mem_replicate.mp h).2]; exact ⟨y,a⟩
  · intro k j h; rw [(List.mem_replicate.mp h).2]; exact ⟨Nat.one_pos,b⟩
  · intro k
    simp only [List.sum_replicate_nat,mul_one]
    have := Nat.mul_le_mul_right i (show k.val ≤ q-1 by omega)
    omega
  · intro k l h
    apply Fin.ext
    simp only [List.sum_replicate_nat] at h
    exact Nat.eq_of_mul_eq_mul_right y h

end
end GraphCounts.BitLayer.OnePass.Cut
