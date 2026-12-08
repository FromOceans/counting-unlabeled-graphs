import GraphCounts.AllCells

/-! Count tuples of actual permutations by the fibers of their cycle shapes. -/
namespace GraphCounts.Decode
open Finset Mark
noncomputable section
variable {k : ℕ} {n : Fin k → ℕ}

abbrev TuplePerm (n : Fin k → ℕ) := (i : Fin k) → PermN (n i)
def tupleShape (q : TuplePerm n) (i : Fin k) := (shape (q i)).parts

theorem fiber_card {N : ℕ} {M : Shape} (hp : Positive M) (hs : M.sum = N) :
    ((univ : Finset (PermN N)).filter (fun q => (shape q).parts = M)).card = number M := by
  have hh := class_digit (n := N) (c := M.card) (R := M) (mem_types.mpr ⟨hp,hs,rfl⟩) 1
  simpa using hh

theorem tuple_fiber (R : Fin k → Shape) (hp : ∀ i, Positive (R i))
    (hs : ∀ i, (R i).sum = n i) :
    ((univ : Finset (TuplePerm n)).filter (fun q => tupleShape q = R)).card =
      ∏ i, number (R i) := by
  let e : {q : TuplePerm n // tupleShape q = R} ≃
      ((i : Fin k) → {q : PermN (n i) // (shape q).parts = R i}) :=
    { toFun := fun q i => ⟨q.val i,congrFun q.property i⟩
      invFun := fun f => ⟨fun i => (f i).val,funext fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_subtype,fiber_card (hp i) (hs i)]

theorem selected_card {N : ℕ} (s : Finset Shape)
    (valid : ∀ M ∈ s, Positive M ∧ M.sum = N) :
    (selected N s).card = ∑ M ∈ s, number M := by
  have hm (q) (hq : q ∈ selected N s) : (shape q).parts ∈ s := (mem_filter.mp hq).2
  have he := sum_fiberwise_of_maps_to (g := fun q => (shape q).parts) hm (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [← he]
  apply sum_congr rfl
  intro M hM
  rw [← fiber_card (valid M hM).1 (valid M hM).2]
  congr 1
  ext q
  simp only [selected,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact hM,h⟩⟩

namespace Target
variable (u : Target k)
open scoped Classical in
def tuples (n : Fin k → ℕ) :=
  (univ : Finset (TuplePerm n)).filter (fun q => u.realizes (lists (tupleShape q)))

def families (n : Fin k → ℕ) := (u.tuples n).image tupleShape

theorem family_iff (R : Fin k → Shape) :
    R ∈ u.families n ↔ (∀ i, Positive (R i) ∧ (R i).sum = n i) ∧ u.realizes (lists R) := by
  classical
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ⟨fun i => ⟨fun _ hx => (shape (q i)).parts_pos hx,(shape (q i)).parts_sum⟩,
      (mem_filter.mp hq).2⟩
  · rintro ⟨hv,hu⟩
    have ex (i : Fin k) : ∃ q : PermN (n i), (shape q).parts = R i := by
      have h := number_z (hv i).1
      have hp : 0 < number (R i) := Nat.pos_of_ne_zero (fun he => by
        rw [he,zero_mul] at h; exact (Nat.factorial_pos _).ne h)
      rw [← fiber_card (hv i).1 (hv i).2] at hp
      obtain ⟨q,hq⟩ := card_pos.mp hp
      exact ⟨q,(mem_filter.mp hq).2⟩
    choose q hq using ex
    have he : tupleShape q = R := funext hq
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact hu⟩,he⟩

theorem tuples_card (n : Fin k → ℕ) :
    (u.tuples n).card = ∑ R ∈ u.families n, ∏ i, number (R i) := by
  classical
  have hm (q) (hq : q ∈ u.tuples n) : tupleShape q ∈ u.families n := mem_image_of_mem _ hq
  have he := sum_fiberwise_of_maps_to (g := tupleShape) hm (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [← he]
  apply sum_congr rfl
  intro R hR
  obtain ⟨hv,hu⟩ := (u.family_iff R).mp hR
  rw [← tuple_fiber R (fun i => (hv i).1) (fun i => (hv i).2)]
  congr 1
  ext q
  simp only [tuples,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact hu,h⟩⟩

end Target
end
end GraphCounts.Decode
