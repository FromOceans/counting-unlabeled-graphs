import GraphCounts.RowCodes

/-! Integer error estimates for row products. No real logarithms or rounding
assumptions enter the agreement decoder. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {ι α β γ : Type} [DecidableEq ι] [DecidableEq α]
variable {p : ι × α → ℕ} {lo : ι → ℕ} {D : ℕ}

def floorProduct (lo : ι → ℕ) (I : Finset ι) := ∏ i ∈ I, lo i

structure Narrow (p : ι × α → ℕ) (lo : ι → ℕ) (D : ℕ) : Prop where
  large : ∀ i, D ≤ lo i
  lower : ∀ i a, lo i ≤ p (i,a)
  upper : ∀ i a, D * p (i,a) ≤ (D+1) * lo i

variable (w : Narrow p lo D)
include w
omit [DecidableEq α] in
theorem product_estimate (I : Finset ι) (x : ι → α) (hd : 0 < D)
    (hk : 2*I.card ≤ D) :
    D * code p I x ≤ (D+2*I.card) * floorProduct lo I := by
  induction I using Finset.induction_on with
  | empty => simp [code,floorProduct]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hk ⊢
    have h := ih (by omega)
    have e : (D+2*I.card)*(D+1) ≤ D*(D+2*(I.card+1)) := by nlinarith
    unfold code floorProduct at *
    rw [prod_insert hi,prod_insert hi]
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = (D * ∏ j ∈ I, p (j,x j)) * (D * p (i,x i)) := by ring
      _ ≤ ((D+2*I.card) * ∏ j ∈ I, lo j) * ((D+1) * lo i) :=
        Nat.mul_le_mul h (w.upper i (x i))
      _ = (D+2*I.card)*(D+1) * (lo i * ∏ j ∈ I, lo j) := by ring
      _ ≤ _ := by rw [← mul_assoc D]; exact Nat.mul_le_mul_right _ e

omit [DecidableEq α] in
theorem proper_estimate (I U : Finset ι) (x : ι → α) (hd : 0 < D)
    (hk : 2*I.card ≤ D) (hu : U ⊂ I) :
    D * code p U x ≤ 2 * floorProduct lo I := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_of_ssubset hu
  have hsub : insert i U ⊆ I := insert_subset hi hu.1
  have he : D * code p U x ≤ code p I x := by
    calc
      _ ≤ p (i,x i) * code p U x := Nat.mul_le_mul_right _ ((w.large i).trans (w.lower i _))
      _ = code p (insert i U) x := by simp [code,hn]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' hsub
        (fun j _ _ => hd.trans_le ((w.large j).trans (w.lower j _)))
  apply Nat.le_of_mul_le_mul_left _ hd
  apply (Nat.mul_le_mul_left D he).trans
  apply (product_estimate w I x hd hk).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The width denominator may be larger than the required threshold. -/
theorem narrow_agreement (S T : Finset ι) (L : Finset β) (R : Finset γ)
    (x : β → ι → α) (y : γ → ι → α)
    (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
    (width : 2*((S ∩ T).card+1)*(L.card*R.card+1) ≤ D) :
    G (encoded p S L x) (encoded p T R y) / floorProduct lo (S ∩ T) =
      ((L ×ˢ R).filter (fun z => ∀ i ∈ S ∩ T, x z.1 i = y z.2 i)).card := by
  let I := S ∩ T
  let q := L.card*R.card+1
  let b := floorProduct lo I
  change 2*(I.card+1)*q ≤ D at width
  have hq : 0 < q := Nat.succ_pos _
  have hk := (Nat.le_mul_of_pos_right (2*(I.card+1)) hq).trans width
  have hd : 0 < D := by omega
  have hb : 0 < b := Finset.prod_pos fun i _ => hd.trans_le (w.large i)
  have budget : L.card*R.card*(b/q) < b := by
    by_cases hz : b/q = 0
    · rw [hz,mul_zero]; exact hb
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pos_of_ne_zero hz))
      (Nat.mul_div_le b q)
  apply agreement_floor p S T L R x y pr inj budget
  · intro a _
    have hl : b ≤ code p I (x a) := Finset.prod_le_prod' fun i _ => w.lower i _
    refine ⟨hl,?_⟩
    have he : D * code p I (x a) ≤ (D+2*I.card)*b :=
      product_estimate w I _ hd (by omega)
    have h : code p I (x a) - b ≤ b/q := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*(I.card+1))
      rw [mul_comm (code p I (x a) - b),← mul_assoc]
      apply (Nat.mul_le_mul_right _ width).trans
      rw [Nat.mul_sub]
      apply Nat.sub_le_iff_le_add.mpr; nlinarith
    change code p I (x a) ≤ b + b/q
    omega
  · intro a _ U hu
    apply (Nat.le_div_iff_mul_le hq).mpr
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [mul_comm (code p U (x a)),← mul_assoc]
    have h2 : 2*q ≤ D := (Nat.mul_le_mul_right q (by omega : 2 ≤ 2*(I.card+1))).trans width
    exact (Nat.mul_le_mul_right _ h2).trans (proper_estimate w I U _ hd (by omega) hu)

/-- For two cells on one schema the zero test is exact disjointness of
their encoded supports, even if either input repeats rows. -/
theorem disjoint_iff (S : Finset ι) (L : Finset β) (R : Finset γ)
    (x : β → ι → α) (y : γ → ι → α)
    (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
    (width : 2*(S.card+1)*(L.card*R.card+1) ≤ D) :
    Disjoint (encoded p S L x).toFinset (encoded p S R y).toFinset ↔
      G (encoded p S L x) (encoded p S R y) / floorProduct lo S = 0 := by
  have h := narrow_agreement w S S L R x y pr inj (by simpa using width)
  simp only [inter_self] at h
  rw [h,card_eq_zero,Finset.disjoint_left,Finset.eq_empty_iff_forall_notMem]
  simp only [List.mem_toFinset,encoded,List.mem_map,Finset.mem_toList,mem_filter,mem_product]
  constructor
  · rintro hd ⟨b,c⟩ ⟨⟨hb,hc⟩,he⟩
    exact hd ⟨b,hb,rfl⟩ ⟨c,hc,((code_eq_iff p pr inj S _ _).mpr he).symm⟩
  · rintro he _ ⟨b,hb,rfl⟩ ⟨c,hc,e⟩
    exact he (b,c) ⟨⟨hb,hc⟩,(code_eq_iff p pr inj S _ _).mp e.symm⟩

end GraphCounts.Decode.Row
