import GraphCounts.RowRigidity

/-! Recover column incidence totals from the excess gcd score. -/
namespace GraphCounts.Decode.Row
open Finset
variable {α β : Type} (L : Finset β) (P : Finset α) (size : β → ℕ) (p : α → ℕ)

def hitsAt (b : β) := P.filter fun a => p a ∣ size b

def eventScore := ∑ b ∈ L, ∑ a ∈ P, (Nat.gcd (p a) (size b) - 1)

theorem eventScore_eq (pr : ∀ a ∈ P, (p a).Prime) :
    eventScore L P size p = ∑ b ∈ L, ∑ a ∈ hitsAt P size p b, (p a - 1) := by
  unfold eventScore hitsAt
  apply sum_congr rfl
  intro b _
  rw [sum_filter]
  apply sum_congr rfl
  intro a ha
  split
  · next h => rw [Nat.gcd_eq_left h]
  · next h =>
      have hc := ((pr a ha).coprime_iff_not_dvd).mpr h
      rw [hc.gcd_eq_one,Nat.sub_self]

theorem event_interval (pr : ∀ a ∈ P, (p a).Prime)
    {lo hi : ℕ} (bounds : ∀ a ∈ P, lo ≤ p a - 1 ∧ p a - 1 ≤ hi) :
    let count := ∑ b ∈ L, (hitsAt P size p b).card
    count * lo ≤ eventScore L P size p ∧ eventScore L P size p ≤ count * hi := by
  dsimp only
  rw [eventScore_eq L P size p pr,sum_mul,sum_mul]
  constructor
  · apply sum_le_sum
    intro b _
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun a ha => (bounds a (mem_filter.mp ha).1).1
  · apply sum_le_sum
    intro b _
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun a ha => (bounds a (mem_filter.mp ha).1).2

theorem event_iff (pr : ∀ a ∈ P, (p a).Prime)
    {lo hi : ℕ} (bounds : ∀ a ∈ P, lo ≤ p a - 1 ∧ p a - 1 ≤ hi)
    (ord : lo ≤ hi) (gap : L.card * (hi-lo) < lo) :
    L.card * lo ≤ eventScore L P size p ∧ eventScore L P size p ≤ L.card * hi ↔
      ∑ b ∈ L, (hitsAt P size p b).card = L.card := by
  have h := event_interval L P size p pr bounds
  constructor
  · exact fun he => incidence_count ord gap he h
  · intro e
    dsimp only at h
    rw [e] at h
    exact h

open Mark in
theorem gcd_event (pr : ∀ a ∈ P, (p a).Prime) :
    G (P.toList.map p) (L.toList.map size) =
      P.card * L.card + eventScore L P size p := by
  classical
  unfold G F eventScore
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ P.nodup_toList,toList_toFinset,sum_comm (s := L)]
  have e : P.card * L.card = ∑ _a ∈ P, ∑ _b ∈ L, (1 : ℕ) := by simp
  rw [e,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← List.sum_toFinset _ L.nodup_toList,toList_toFinset,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have := Nat.gcd_pos_of_pos_left (size b) (pr a ha).pos
  omega

end GraphCounts.Decode.Row
