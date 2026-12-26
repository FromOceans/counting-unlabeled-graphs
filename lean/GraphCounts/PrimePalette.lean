import GraphCounts.PrimeCrossRank

/-! Color two distinguished points differently and keep a small
set grey. At most half the colorings are lost to the grey condition. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
variable {α : Type} [DecidableEq α] {q : ℕ}

theorem grey_bound (q k : ℕ) (h : 2 ≤ q) :
    (q-2*k)*q^k ≤ q*(q-2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ (q-2),← mul_assoc q]
    by_cases a : q ≤ 2*(k+1)
    · simp [Nat.sub_eq_zero_of_le a]
    have eq := Nat.sub_add_cancel (show 2*k ≤ q by omega)
    have u := Nat.sub_add_cancel h
    have v := Nat.sub_add_cancel (show 2*(k+1) ≤ q by omega)
    have s : (q-2*(k+1))*q ≤ (q-2*k)*(q-2) := by
      nlinarith [Nat.mul_le_mul_right (q-2*k) (show 2 ≤ q by omega)]
    apply le_trans _ (Nat.mul_le_mul_right (q-2) ih)
    exact le_trans (le_of_eq (by ring : (q-2*(k+1))*(q^k*q) = (q-2*(k+1))*q*q^k))
      ((Nat.mul_le_mul_right _ s).trans_eq (by ring))

def palette (q : ℕ) (a b : α) (D : Finset α) (i : α) :=
  if i = a then ({0} : Finset ℕ) else if i = b then {1}
  else if i ∈ D then Ico 2 q else range q

variable [Fintype α]
def colorings (α : Type) [DecidableEq α] [Fintype α] (q : ℕ) :=
  Fintype.piFinset (fun _ : α => range q)

def favorable (q : ℕ) (a b : α) (D : Finset α) :=
  Fintype.piFinset (palette q a b D)

theorem color_product {a b : α} {D : Finset α} (x : a ≠ b) (y : a ∉ D) (z : b ∉ D)
    (q : ℕ) :
    (favorable q a b D).card*q*q = (q-2)^D.card*q^(Fintype.card α-D.card) := by
  have e (i : α) : (palette q a b D i).card * (if i = a then q else 1) *
      (if i = b then q else 1) = if i ∈ D then q-2 else q := by
    by_cases l : i = a
    · subst i; simp [palette,x,y]
    by_cases r : i = b
    · subst i; simp [palette,l,z]
    by_cases t : i ∈ D <;> simp [palette,l,r,t]
  have h := prod_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => e i)
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',prod_ite_eq'] at h
  have s : univ.filter (fun i => i ∈ D) = D := by ext; simp
  have u := prod_filter_mul_prod_filter_not univ (fun i => i ∈ D)
    (fun i => if i ∈ D then q-2 else q)
  rw [s] at u
  have c : (univ.filter fun i => i ∉ D) = univ \ D := by ext; simp
  have a₁ : (∏ i ∈ D, if i ∈ D then q-2 else q) = ∏ _ ∈ D, (q-2) :=
    by apply prod_congr rfl; intro i hi; exact if_pos hi
  have a₂ : (∏ i ∈ univ \ D, if i ∈ D then q-2 else q) = ∏ _ ∈ univ \ D, q :=
    prod_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2
  rw [c,a₁,a₂,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),card_univ] at u
  simp only [mem_univ,if_true] at h
  rw [favorable,Fintype.card_piFinset,h,← u]

theorem color_fraction {a b : α} {D : Finset α} (x : a ≠ b) (y : a ∉ D) (z : b ∉ D)
    (h : 2 ≤ q) (l : 4*D.card ≤ q) :
    (colorings α q).card ≤ 2*((favorable q a b D).card*q*q) := by
  have u : q^D.card ≤ 2*(q-2)^D.card := by
    have v := grey_bound q D.card h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    nlinarith [Nat.mul_le_mul_right (q^D.card) (show q ≤ 2*(q-2*D.card) by omega)]
  rw [color_product x y z,colorings,Fintype.card_piFinset]
  simp only [card_range,prod_const,card_univ]
  rw [← mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ u)
  rw [← pow_add,Nat.add_sub_of_le (card_le_univ D)]

end GraphCounts.BitLayer.OnePass.Cut
