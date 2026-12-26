import GraphCounts.PrimeGram
import GraphCounts.PrimeLower
import GraphCounts.MergeCount

/-! A square minor at the cut after the p block. A column is a
smooth partition padded with fixed points. Its total determines
which rows can have a nonzero entry. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
noncomputable section

def tensor (n : ℕ) (L K : List ℕ) : ℚ :=
  if (L++K).sum = n then
    (n.factorial : ℚ)*2^energy (L++K) / z (L++K)
  else 0

def padding (n p : ℕ) (R : Histogram) := n-(p+1)*R.sum
def column (n p : ℕ) (R : Histogram) := R.toList ++ List.replicate (padding n p R) 1

def rowScale (n p : ℕ) (R : Histogram) : ℚ :=
  (n.factorial : ℚ)*2^(energy (witness p R)+padding n p R*R.card) / z (witness p R)

def colScale (n p : ℕ) (R : Histogram) : ℚ :=
  2^energy (column n p R) / (z (column n p R) : ℚ)

variable {n p : ℕ} {R T : Histogram}

theorem energy_join (L K : List ℕ) :
    energy (L++K) = energy L + energy K + G L K := by
  induction L with
  | nil => simp [energy,G]
  | cons x L ih =>
    have e : F x (L++K) = F x L + F x K := by simp [F]
    have y : G (x::L) K = F x K + G L K := rfl
    rw [List.cons_append,energy,energy,ih,e,y]
    omega

theorem smooth_info (h : R ∈ smoothBags n p (p+1)) :
    (p+1)*R.sum ≤ n ∧ ∀ i ∈ R.toList, 0 < i ∧ (word i).headD 0 < p := by
  obtain ⟨b,g⟩ := (smooth_mem (Nat.succ_pos p)).mp h
  exact ⟨b,fun _ a => g _ (Multiset.mem_toList.mp a)⟩

theorem col_info (h : T ∈ smoothBags n p (p+1)) (g : Nat.Prime p) :
    ∀ i ∈ column n p T, 0 < i ∧ (word i).headD 0 < p := by
  intro i hi
  rcases List.mem_append.mp hi with a|a
  · exact (smooth_info h).2 i a
  · rw [(List.mem_replicate.mp a).2]
    simp [word,g.pos]

theorem column_weight (h : T ∈ smoothBags n p (p+1)) :
    p*T.sum + (column n p T).sum = n := by
  have a := (smooth_info h).1
  rw [column,List.sum_append,Multiset.sum_toList,List.sum_replicate_nat,mul_one,padding]
  rw [Nat.succ_mul] at *
  omega

theorem separates_weight (g : Nat.Prime p) (k : T ∈ smoothBags n p (p+1)) :
    (witness p R ++ column n p T).sum = n ↔ R.sum = T.sum := by
  rw [List.sum_append,witness_sum]
  have z := column_weight k
  constructor
  · intro e
    exact Nat.mul_left_cancel g.pos (Nat.add_right_cancel (e.trans z.symm))
  · intro e; rwa [e]

theorem disjoint_lengths (g : Nat.Prime p) (k : T ∈ smoothBags n p (p+1)) (R : Histogram) :
    ∀ x ∈ witness p R, x ∉ column n p T := by
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,b⟩ := col_info k g _ hy
  exact below_head (word_valid _) b g (by rw [word_prod a]; exact dvd_mul_right _ _)

theorem cross_padding (g : Nat.Prime p) (k : T ∈ smoothBags n p (p+1)) (R : Histogram) :
    G (witness p R) (column n p T) = G R.toList T.toList + padding n p T * R.card := by
  have y : G T.toList (witness p R) = G T.toList R.toList := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    obtain ⟨a,b⟩ := (smooth_info k).2 x hx
    exact witness_read g a b R
  rw [G_symm,column,G_append,y,G_symm T.toList]
  simp [G,F,witness,Function.comp_def]

end
end GraphCounts.BitLayer.OnePass.Cut
