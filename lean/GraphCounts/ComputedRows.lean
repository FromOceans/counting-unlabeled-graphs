import GraphCounts.BandSearch

/-! Instantiate the row tests with the executable prime search. -/
namespace GraphCounts.Decode.Row
open Finset Mark

def radius (m c k : ℕ) := m + (c+1)*(2^k + 2*k + 4)

theorem radius_ge (m c k : ℕ) : m ≤ radius m c k := Nat.le_add_right _ _

theorem radius_bounds (m c k r : ℕ) (hr : radius m c k ≤ r) :
    (c+1)*2^k ≤ rowBase r ∧ 2*k*(c+1) < denominator r ∧
      2*c+4 ≤ denominator r := by
  have h : m + (c+1)*(2^k + 2*k + 4) < denominator r := hr.trans_lt (denominator_bounds r).1
  have he : denominator r ≤ rowBase r := Nat.le_self_pow (by decide : 4 ≠ 0) _
  change (c+1)*2^k ≤ rowBase r ∧ 2*k*(c+1) < denominator r ∧ 2*c+4 ≤ denominator r
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (c+1) (2*k),Nat.add_mul c 1 4] at h
  omega

theorem search_gap {r m c : ℕ} (hm : m ≤ r) (hc : 2*c+4 ≤ denominator r) (j : ℕ) :
    c*((searchBand r m j).2 - (searchBand r m j).1) < (searchBand r m j).1 - 1 := by
  have hl := (label_narrow hm).large j
  have he := (search_spec hm j).2.2.2.1
  let l := (searchBand r m j).1
  let u := (searchBand r m j).2
  change denominator r ≤ l at hl
  change denominator r*u ≤ (denominator r+1)*l at he
  have h : denominator r*(u-l) ≤ l := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hh := (Nat.mul_le_mul_right (u-l) (show 2*c ≤ denominator r by omega)).trans h
  change c*(u-l) < l-1
  rw [mul_assoc] at hh
  omega

variable {β : Type}
theorem computed_rows_iff (m : ℕ) [NeZero m] (L : Finset β) (S : Finset ℕ)
    (size : β → ℕ) (pos : ∀ b ∈ L, 0 < size b)
    {r : ℕ} (hr : radius m L.card S.card ≤ r) :
    let p := labelAt ((radius_ge m L.card S.card).trans hr)
    let lo := fun j => (searchBand r m j).1
    let hi := fun j => (searchBand r m j).2
    ((∑ b ∈ L, size b < (L.card+1)*floorProduct lo S) ∧
      ∀ j ∈ S, L.card * (lo j - 1) ≤ measured p L size j ∧
        measured p L size j ≤ L.card * (hi j - 1)) ↔
      ∃ x : β → ℕ → Fin m, ∀ b ∈ L, size b = code p S (x b) := by
  have hm := (radius_ge m L.card S.card).trans hr
  obtain ⟨large,width,hd⟩ := radius_bounds _ _ _ _ hr
  have he : denominator r ≤ rowBase r := Nat.le_self_pow (by decide : 4 ≠ 0) _
  apply row_tests_iff (label_prime hm) (label_injective hm) L S size _
    (label_narrow hm) (B := rowBase r) (by omega) pos
  · intro j _
    have hj := search_spec hm j
    exact ⟨hj.1,hj.2.1.trans hj.2.2.1⟩
  · assumption
  · assumption
  · exact fun j _ a => (mem_band.mp (label_mem hm j a)).2.1.le
  · exact fun j _ => search_gap hm hd j

theorem computed_score {m r : ℕ} (hm : m ≤ r) (j : ℕ)
    (L : Finset β) (size : β → ℕ) (A B : List ℕ)
    (ha : A.Perm (initialPrimes (searchBand r m j).1).toList)
    (hb : B.Perm (initialPrimes (searchBand r m j).2).toList) :
    measured (labelAt hm) L size j =
      G B (L.toList.map size) - G A (L.toList.map size) - m*L.card := by
  rw [band_score (search_spec hm j).2.1 _ A B ha hb]
  unfold measured
  rw [Fintype.card_fin,← gcd_perm (label_perm hm j)]
  rfl

end GraphCounts.Decode.Row
