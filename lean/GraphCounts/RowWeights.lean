import GraphCounts.PrimePlan

/-! Centralizer cancellation for relation cells and fixed auxiliary groups. -/
namespace GraphCounts.Decode
open Finset Mark
variable {k t : ℕ}

theorem z_nodup {L : List ℕ} (h : L.Nodup) : z L = L.prod := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    rw [z,List.count_eq_zero_of_not_mem hx,ih hl,List.prod_cons]
    simp

/-- Each cell contains distinct row codes. Disjointness and coverage are
only required within this block, so different relations may reuse codes. -/
theorem partition_weight (R : Fin k → Shape) (s : Finset (Fin k)) (rows : Finset ℕ)
    (nd : ∀ i ∈ s, (R i).Nodup)
    (disj : (s : Set (Fin k)).PairwiseDisjoint (fun i => (R i).toFinset))
    (cover : s.biUnion (fun i => (R i).toFinset) = rows) :
    ∏ i ∈ s, z (lists R i) = ∏ x ∈ rows, x := by
  rw [← cover,prod_biUnion disj]
  apply prod_congr rfl
  intro i hi
  have h : (lists R i).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [lists,Multiset.coe_toList]
    exact nd i hi
  rw [z_nodup h]
  have e : (lists R i).toFinset = (R i).toFinset := by ext; simp [lists]
  rw [← e]
  exact ((List.prod_toFinset id h).trans (by rw [List.map_id_fun]; rfl)).symm

def vertexFactor (n : Fin k → ℕ) := ∏ i, (n i).factorial

theorem shape_weight (n : Fin k → ℕ) (R : Fin k → Shape)
    (valid : ∀ i, Positive (R i) ∧ (R i).sum = n i) :
    (∏ i, number (R i)) * (∏ i, z (lists R i)) = vertexFactor n := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact (number_z (valid i).1).trans (congrArg Nat.factorial (valid i).2)

namespace Target
variable (n : Fin k → ℕ) (u : Target k)

def recoverFamilies (Z : ℕ) (v : ↥(tupleQueries n) → ℕ) :=
  u.recoverTuples n v * Z / vertexFactor n

theorem recoverFamilies_correct (Z : ℕ)
    (uniform : ∀ R ∈ u.families n, ∏ i, z (lists R i) = Z)
    (v : ↥(tupleQueries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.recoverFamilies n Z v = (u.families n).card := by
  rw [recoverFamilies,u.recoverTuples_correct n v hv,u.tuples_card,sum_mul]
  apply Nat.div_eq_of_eq_mul_right (Finset.prod_pos fun i _ => Nat.factorial_pos (n i))
  calc
    _ = ∑ _R ∈ u.families n, vertexFactor n := by
      apply sum_congr rfl
      intro R hR
      rw [← uniform R hR]
      exact shape_weight n R ((u.family_iff R).mp hR).1
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]; rfl

/-- A block can be a partition of a relation or a fixed auxiliary shape.
Its internal weight is allowed to vary across cells. -/
theorem recoverBlocks_correct (block : Fin k → Fin t) (weight : Fin t → ℕ)
    (hw : ∀ R ∈ u.families n, ∀ j,
      ∏ i ∈ univ.filter (fun i => block i = j), z (lists R i) = weight j)
    (v : ↥(tupleQueries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.recoverFamilies n (∏ j, weight j) v = (u.families n).card := by
  apply u.recoverFamilies_correct n _ _ v hv
  intro R hR
  rw [← prod_fiberwise univ block (fun i => z (lists R i))]
  exact prod_congr rfl fun j _ => hw R hR j

end Target
end GraphCounts.Decode

namespace GraphCounts.Decode

/-- Ordered pairs of equal entries, counting positions even when codes repeat. -/
def equalPairs (L : List ℕ) := (L.map (fun x => L.count x)).sum

theorem equalPairs_cons (x : ℕ) (L : List ℕ) :
    equalPairs (x :: L) = equalPairs L + 1 + 2 * L.count x := by
  have h (R : List ℕ) :
      (R.map (fun y => (x :: L).count y)).sum =
      (R.map (fun y => L.count y)).sum + R.count x := by
    induction R with
    | nil => simp
    | cons y R ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
      by_cases e : x = y
      · subst y; simp; omega
      · simp [e,Ne.symm e]; omega
  unfold equalPairs
  rw [List.map_cons,List.sum_cons,h]
  simp
  omega

theorem equalPairs_ge (L : List ℕ) : L.length ≤ equalPairs L := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih => rw [equalPairs_cons,List.length_cons]; omega

theorem equalPairs_iff (L : List ℕ) : equalPairs L = L.length ↔ L.Nodup := by
  induction L with
  | nil => simp [equalPairs]
  | cons x L ih =>
    rw [equalPairs_cons,List.length_cons,List.nodup_cons,← ih,
      ← List.count_eq_zero]
    have := equalPairs_ge L
    omega

end GraphCounts.Decode
