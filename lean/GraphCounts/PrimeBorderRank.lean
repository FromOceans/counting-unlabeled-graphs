import GraphCounts.PrimeBorderUpper

/-! A cut separating length one gives an n by n approximate identity.
This matches the construction for arbitrarily small absolute error. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {s n : ℕ} {ε : ℚ} {f : Fin s → ℕ → ℕ → ℚ}

def rowWeight (i : Fin n) := if i.val = 0 then 0 else i.val+1

def oneRow (i : Fin n) := if i.val = 0 then [] else [i.val+1]

def oneCol (i : Fin n) := List.replicate (n-rowWeight i) 1

theorem identity_weight (i j : Fin n) : n = (oneRow i ++ oneCol j).sum ↔ i = j := by
  simp only [oneRow,oneCol,List.sum_append,List.sum_replicate_nat,mul_one,rowWeight,Fin.ext_iff]
  split_ifs <;> simp only [List.sum_nil,List.sum_cons,add_zero] <;> omega

theorem border_lower (v : 0 < n) (b : (n+1:ℚ)*ε ≤ 1) (h : TestsWithin n ε f) : n ≤ s := by
  let A : Matrix (Fin n) (Fin n) ℚ := productMinor f n oneRow oneCol
  have r (i : Fin n) (x) (y : x ∈ oneRow i) : 2 ≤ x ∧ x ≤ n := by
    unfold oneRow at y
    split at y
    · simp at y
    · rw [List.mem_singleton.mp y]; omega
  have c (i : Fin n) (x) (y : x ∈ oneCol i) : x = 1 := (List.mem_replicate.mp y).2
  have k : A.rank ≤ s := by
    apply product_minor_rank f n (@oneRow n) (@oneCol n) (Icc 2 n).toList [1]
    · intro i p q
      have := (mem_Icc.mp (mem_toList.mp p)).1
      have := List.mem_singleton.mp q
      omega
    · exact fun i x y => mem_toList.mpr (mem_Icc.mpr (r i x y))
    · exact fun i x y => List.mem_singleton.mpr (c i x y)
  have g (i j : Fin n) : |A i j - (if i = j then 1 else 0)| ≤ ε := by
    have y : OnMenu n (oneRow i ++ oneCol j) := by
      intro x w
      rcases List.mem_append.mp w with a|a
      · have := r i x a; omega
      · rw [c j x a]; exact ⟨Nat.one_pos,v⟩
    simpa only [A,productMinor,Matrix.of_apply,identity_weight] using h _ y
  have d (j : Fin n) : 1-ε ≤ A j j := by
    have a := g j j
    rw [if_pos rfl,abs_le] at a
    linarith
  have u : ε < 1 := by
    have p : (1:ℚ) ≤ n := by exact_mod_cast v
    by_contra! y
    nlinarith
  have t : Fintype.card (Fin n) ≤ A.rank := by
    apply scaled_full_rank A (fun _ => 1) (by intros; norm_num)
    · intro j; linarith [d j]
    · intro i j ne
      have a := g i j
      rw [if_neg ne,sub_zero] at a
      rw [Fintype.card_fin,mul_one,one_mul]
      exact (mul_le_mul_of_nonneg_left a (by positivity : (0:ℚ) ≤ n)).trans
        (by linarith [d j])
  simpa using t.trans k

theorem weight_border (v : 0 < n) (a : 0 < ε) (b : (n+1:ℚ)*ε ≤ 1) :
    (∃ f : Fin n → ℕ → ℕ → ℚ, TestsWithin n ε f) ∧
    (∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), TestsWithin n ε f → n ≤ s) :=
  ⟨border_upper v a,fun _ => border_lower v b⟩

end
end GraphCounts.BitLayer.OnePass.Cut
