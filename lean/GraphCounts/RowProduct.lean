import GraphCounts.Screening

/-! Eliminate the enumeration of relation rows from the correction factor.
For each coordinate, each prime occurs once per assignment to the other
coordinates. The formula also handles the empty schema. -/
namespace GraphCounts.Decode.Row
open Finset
variable {m K : ℕ}

theorem coordinate_product {α : Type} [DecidableEq α] [Fintype α]
    (j : α) (f : Fin m → ℕ) :
    (∏ x : α → Fin m, f (x j)) = (∏ a, f a) ^ (m^(Fintype.card α-1)) := by
  have h : Fintype.card {i : α // i ≠ j} = Fintype.card α - 1 := by
    simp
  rw [Fintype.prod_equiv (Equiv.funSplitAt j (Fin m)) (fun x => f (x j)) (fun z => f z.1) (fun _ => rfl),
    Fintype.prod_prod_type]
  simp only [prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,h,prod_pow]

theorem label_product {r : ℕ} (hm : m ≤ r) (j : ℕ) :
    (∏ a : Fin m, labelAt hm (j,a)) = ∏ x ∈ found r m j, x := by
  rw [← label_image hm j,prod_image]
  · intro a _ b _ h
    exact congrArg Prod.snd (label_injective hm h)

theorem row_product [NeZero m] (S : Finset ℕ) :
    (∏ x ∈ rowCodes m K S, x) =
      (∏ j ∈ S, ∏ x ∈ found (commonRadius m K) m j, x) ^ (m^(S.card-1)) := by
  rw [rowCodes,prod_image]
  · unfold code
    rw [prod_comm,← prod_pow]
    apply prod_congr rfl
    intro j hj
    let a : ↥S := ⟨j,hj⟩
    have t := coordinate_product a (fun b : Fin m => labelAt (common_ge m K) (j,b))
    rw [label_product,Fintype.card_coe] at t
    simpa only [extendRow,dif_pos hj,a] using t
  · intro x _ y _ e
    have h := (code_eq_iff _ (label_prime (common_ge m K))
      (label_injective (common_ge m K)) S _ _).mp e
    funext a
    simpa [extendRow,a.property] using h a.val a.property

end GraphCounts.Decode.Row
