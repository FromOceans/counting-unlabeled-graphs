import GraphCounts.PrimeTree

/-! Cutting the outgoing wire of a subtree gives an explicit
rank factorization. Only values on partial inputs of weight at most
n on each side of the cut are used. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
noncomputable section

variable {w n : ℕ} {s t : Contraction w}

def outside (s t : Contraction w) :=
  (leaves t).filter fun i => decide (i ∉ leaves s)

theorem outside_iff (i : ℕ) : i ∈ outside s t ↔ i ∈ leaves t ∧ i ∉ leaves s := by
  simp [outside]

def Represents (n : ℕ) (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ) :=
  ∀ X : List ℕ, (∀ i ∈ X, 0 < i ∧ i ∈ leaves t) → (∀ i, X.count i ≤ n) →
    out (contract t (fun i => X.count i)) = tensor n X []

theorem wire_sum (f : Wire w →ₗ[ℚ] ℚ) (v : Wire w) :
    f v = ∑ i, v i * f (Pi.single i 1) := by
  have e : (∑ i, v i • (Pi.single i 1 : Wire w)) = v := by
    funext j
    rw [sum_apply,sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne (Ne.symm ne)]
    · simp
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg f e).symm

theorem available_count {R : Histogram} {P : List ℕ} (h : R ∈ available n P) (i : ℕ) :
    R.toList.count i ≤ n := by
  obtain ⟨b,u⟩ := available_iff.mp h
  have e := Excess.sum_floor (L := R.toList) (b := 1)
    (fun j hj => (u j (Multiset.mem_toList.mp hj)).1)
  rw [mul_one,Multiset.sum_toList] at e
  exact List.count_le_length.trans (e.trans b)

def factorTable (n : ℕ) (t : Contraction w) (out : Wire w →ₗ[ℚ] ℚ)
    (P J : List ℕ) : Matrix ↥(available n P) ↥(available n J) ℚ :=
  Matrix.of fun R T => out (contract t (fun i => (R.val.toList ++ T.val.toList).count i))

theorem subtree_factor (n : ℕ) (a : Subtree s t) (u : (leaves t).Nodup)
    (out : Wire w →ₗ[ℚ] ℚ) :
    ∃ (A : Matrix ↥(available n (leaves s)) (Fin w) ℚ)
      (B : Matrix (Fin w) ↥(available n (outside s t)) ℚ),
      factorTable n t out (leaves s) (outside s t) = A * B := by
  classical
  let P := leaves s
  let J := outside s t
  let freq := fun (R : Histogram) (i : ℕ) => R.toList.count i
  choose C hc using cut_context a u
  let A : Matrix ↥(available n P) (Fin w) ℚ :=
    Matrix.of fun R i => contract s (freq R.val) i
  let B : Matrix (Fin w) ↥(available n J) ℚ :=
    Matrix.of fun i T => out (C (freq T.val) (Pi.single i 1))
  refine ⟨A,B,?_⟩
  show factorTable n t out P J = A * B
  ext R T
  let X := R.val.toList ++ T.val.toList
  have p (i) (hi : i ∈ R.val.toList) := (available_iff.mp R.property).2 i
    (Multiset.mem_toList.mp hi)
  have q (i) (hi : i ∈ T.val.toList) := (available_iff.mp T.property).2 i
    (Multiset.mem_toList.mp hi)
  have l (i) (hi : i ∈ leaves s) : X.count i = freq R.val i := by
    have z : i ∉ T.val.toList := fun h => (outside_iff i |>.mp (q i h).2).2 hi
    simp [X,freq,List.count_eq_zero_of_not_mem z]
  have r (i) (hi : i ∉ leaves s) : X.count i = freq T.val i := by
    have z : i ∉ R.val.toList := fun h => hi (p i h).2
    simp [X,freq,List.count_eq_zero_of_not_mem z]
  rw [Matrix.mul_apply]
  change out (contract t (fun i => X.count i)) = _
  rw [hc (freq T.val) (freq R.val) (fun i => X.count i) l (fun i _ => r i)]
  exact wire_sum (out.comp (C (freq T.val))) (contract s (freq R.val))

theorem combined_support (a : Subtree s t)
    (R : ↥(available n (leaves s))) (T : ↥(available n (outside s t))) :
    ∀ i ∈ R.val.toList ++ T.val.toList, 0 < i ∧ i ∈ leaves t := by
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨x,y⟩ := (available_iff.mp R.property).2 i (Multiset.mem_toList.mp h)
    exact ⟨x,subtree_mem a i y⟩
  · obtain ⟨x,y⟩ := (available_iff.mp T.property).2 i (Multiset.mem_toList.mp h)
    exact ⟨x,(outside_iff i |>.mp y).1⟩

theorem tree_rank (a : Subtree s t) (u : (leaves t).Nodup)
    {out : Wire w →ₗ[ℚ] ℚ} (v : Represents n t out) :
    (flat n (leaves s) (outside s t)).rank ≤ w := by
  obtain ⟨A,B,f⟩ := subtree_factor n a u out
  have eq : flat n (leaves s) (outside s t) = factorTable n t out (leaves s) (outside s t) := by
    ext R T
    let X := R.val.toList ++ T.val.toList
    have d : ∀ i, X.count i ≤ n := by
      intro i
      unfold X
      rw [List.count_append]
      by_cases h : i ∈ leaves s
      · have z : i ∉ T.val.toList := fun hi => ((outside_iff i).mp
          ((available_iff.mp T.property).2 i (Multiset.mem_toList.mp hi)).2).2 h
        rw [List.count_eq_zero_of_not_mem z,add_zero]
        exact available_count R.property i
      · have z : i ∉ R.val.toList := fun hi => h
          ((available_iff.mp R.property).2 i (Multiset.mem_toList.mp hi)).2
        rw [List.count_eq_zero_of_not_mem z,zero_add]
        exact available_count T.property i
    have e : tensor n R.val.toList T.val.toList = tensor n X [] := by simp [tensor,X]
    exact e.trans (v X (combined_support a R T) d).symm
  rw [eq,f]
  simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

end
end GraphCounts.BitLayer.OnePass.Cut
