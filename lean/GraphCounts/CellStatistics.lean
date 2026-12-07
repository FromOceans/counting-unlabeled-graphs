import GraphCounts.ScoreImage
import GraphCounts.JointHistogram

/-! Read all group statistics from a single marked histogram cell. -/
namespace GraphCounts.Decode
open Finset Mark.Joint
variable {k B n : ℕ} {p : ℕ → ℕ} {L : Fin k → List ℕ}

theorem scale_not_dvd (w : GroupTags p L) (i : Fin k) : ¬p i ∣ groupScale p i := by
  have hc := coprime_scale w.prime w.distinct i
  exact (w.prime i).coprime_iff_not_dvd.mp hc

theorem fixed_multiplicity (w : GroupTags p L) (is : List (Fin k)) (hn : is.Nodup)
    (i : Fin k) (hi : i ∈ is) :
    (combined p L is).count (groupScale p i) = (L i).count 1 := by
  have hf := recover_group w is hn i
  rw [if_pos hi] at hf
  have he := congrArg (List.count (groupScale p i)) hf
  rw [List.count_filter (by simp [scale_not_dvd w i])] at he
  rw [he]
  simpa [groupAt,GroupData.cycles] using multiplicity _ 1 (L i) (group_pos w i)

/-- The three inputs are the cycle count, the pair-orbit count and the
marked gcd sum at 2. The digit order depends only on the group indices. -/
def readMatrix (p : ℕ → ℕ) (is : List (Fin k)) (c e f₂ : ℕ) :=
  readWeights ((orderCells (triangle is)).map (cellWeight p)) (2*e + (2*c-f₂))

theorem cell_statistics (w : GroupTags p L) (hw : TagWindow p k B (2*n^2))
    (hs : ∀ i, (L i).sum ≤ n) (is : List (Fin k)) (hn : is.Nodup) (ha : ∀ i, i ∈ is)
    {M : List ℕ} (perm : (combined p L is).Perm M)
    {marks : List ℕ} {m f : ℕ → ℕ} (h2 : 2 ∈ marks)
    (hp : ∀ i : Fin k, p i ∈ marks) (hd : ∀ i : Fin k, groupScale p i ∈ marks)
    (ht : test marks m f (M : Mark.Shape)) :
    (∀ i, (L i).length = readMiss (p i) M.length (f (p i))) ∧
    (∀ i, (L i).count 1 = m (groupScale p i)) ∧
    readMatrix p is M.length (energy M) (f 2) = (orderCells (triangle is)).map (cellDigit L) := by
  simp only [test,List.all_eq_true,decide_eq_true_eq] at ht
  have hperm : (M : Mark.Shape).toList.Perm M :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have hf (q : ℕ) (hq : q ∈ marks) : F q M = f q :=
    ((hperm.map (Nat.gcd q)).sum_eq.symm).trans (ht q hq).2
  refine ⟨?_,?_,?_⟩
  · intro i
    have hpr (j : ℕ) (hj : j ∈ range k) : (p j).Prime := w.prime ⟨j,mem_range.mp hj⟩
    have he := group_cycles (M := combined p L is) hpr i
    have eq : F (p i) (combined p L is) = F (p i) M := (perm.map (Nat.gcd (p i))).sum_eq
    rwa [split_roundtrip w is hn i (ha i),perm.length_eq,eq,hf _ (hp i)] at he
  · intro i
    rw [← fixed_multiplicity w is hn i (ha i),perm.count_eq]
    simpa only [Multiset.coe_count] using (ht _ (hd i)).1
  · have ho : oddCount (combined p L is) = oddCount M := (perm.map (fun x => x%2)).sum_eq
    have hh : 2*M.length - f 2 = oddCount M := by
      have he := odd_F M
      rw [hf 2 h2] at he
      omega
    rw [readMatrix,hh,← ho,← energy_perm perm]
    exact merged_decode w hw hs is hn

/-- Evaluate the coverage score directly on the supplied histogram cell. -/
theorem cell_score {marks : List ℕ} {m f : ℕ → ℕ} {M : List ℕ}
    (hp : ∀ i : Fin k, p i ∈ marks) (ht : test marks m f (M : Mark.Shape)) :
    coverageScore p k M.length f = coverageScore p k M.length (fun q => F q M) := by
  simp only [test,List.all_eq_true,decide_eq_true_eq] at ht
  have hperm : (M : Mark.Shape).toList.Perm M :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  apply sum_congr rfl
  intro i hi
  have he : F (p i) M = f (p i) :=
    ((hperm.map (Nat.gcd (p i))).sum_eq.symm).trans (ht _ (hp ⟨i,mem_range.mp hi⟩)).2
  exact congrArg (readMiss (p i) M.length) he.symm

end GraphCounts.Decode
