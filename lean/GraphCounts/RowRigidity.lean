import GraphCounts.RowPartition

/-! Global incidence totals rule out repeated coordinates. With dyadic
weights alone, peel the largest coordinate before considering the next. -/
namespace GraphCounts.Decode.Row
open Finset
variable {β : Type}

/-- A column with average one and entries at most one is constant. -/
theorem column_one (L : Finset β) (f : β → ℕ)
    (total : ∑ b ∈ L, f b = L.card) (cap : ∀ b ∈ L, f b ≤ 1) :
    ∀ b ∈ L, f b = 1 := by
  intro b hb
  by_contra h
  have hs := sum_lt_sum cap ⟨b,hb,lt_of_le_of_ne (cap b hb) h⟩
  simp [total] at hs

/-- Each coordinate contributes once per row on average. The capacity
bound on each row then forces exactly one occurrence, coordinate by
coordinate. This avoids an offset in the exponents of the prime ranges. -/
theorem dyadic_rigidity (L : Finset β) (S : Finset ℕ) (m : β → ℕ → ℕ)
    (total : ∀ j ∈ S, ∑ b ∈ L, m b j = L.card)
    (cap : ∀ b ∈ L, ∑ j ∈ S, m b j * 2^j ≤ exponent S) :
    ∀ b ∈ L, ∀ j ∈ S, m b j = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let i := S.max' hs
      have hi : i ∈ S := S.max'_mem hs
      have sub : S.erase i ⊆ range i := by
        intro j hj
        obtain ⟨hne,hm⟩ := mem_erase.mp hj
        exact mem_range.mpr (lt_of_le_of_ne (S.le_max' j hm) hne)
      have he : exponent S = exponent (S.erase i) + 2^i :=
        (sum_erase_add _ _ hi).symm
      have top : ∀ b ∈ L, m b i = 1 := by
        apply column_one L _ (total i hi)
        intro b hb
        have hu := cap b hb
        rw [← sum_erase_add _ _ hi,he] at hu
        have hl := exponent_lt sub
        by_contra! bad
        have := Nat.mul_le_mul_right (2^i) (show 2 ≤ m b i by omega)
        omega
      have rest : ∀ b ∈ L, ∑ j ∈ S.erase i, m b j * 2^j ≤ exponent (S.erase i) := by
        intro b hb
        have hu := cap b hb
        rw [← sum_erase_add _ _ hi,he,top b hb,one_mul] at hu
        exact Nat.le_of_add_le_add_right hu
      intro b hb j hj
      by_cases h : j = i
      · exact h.symm ▸ top b hb
      exact ih (S.erase i) (erase_ssubset hi)
        (fun a ha => total a (mem_of_mem_erase ha)) rest b hb j (mem_erase.mpr ⟨h,hj⟩)
    · simp [not_nonempty_iff_eq_empty.mp hs]

/-- The measured sum lies in both the observed and the expected
incidence intervals. The width condition separates adjacent counts. -/
theorem incidence_count {c actual lower upper score : ℕ}
    (hl : lower ≤ upper) (gap : c * (upper-lower) < lower)
    (expected : c*lower ≤ score ∧ score ≤ c*upper)
    (observed : actual*lower ≤ score ∧ score ≤ actual*upper) :
    actual = c := by
  rw [Nat.mul_sub] at gap
  rcases lt_trichotomy actual c with h | h | h
  · have := Nat.mul_le_mul_right upper (show actual+1 ≤ c from h)
    rw [Nat.add_mul,one_mul] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_right lower (show c+1 ≤ actual from h)
    rw [Nat.add_mul,one_mul] at this
    omega

/-- The total mass leaves no room to double even one of the divisors. -/
theorem exact_of_mass (L : Finset β) (size d : β → ℕ) (base : ℕ)
    (pos : ∀ b ∈ L, 0 < size b) (dvd : ∀ b ∈ L, d b ∣ size b)
    (low : ∀ b ∈ L, base ≤ d b)
    (mass : ∑ b ∈ L, size b < (L.card+1)*base) :
    ∀ b ∈ L, size b = d b := by
  classical
  intro b hb
  have lower (a) (ha : a ∈ L) := (low a ha).trans (Nat.le_of_dvd (pos a ha) (dvd a ha))
  have hrest := sum_le_sum (s := L.erase b)
    (fun a ha => lower a (mem_of_mem_erase ha))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hb] at hrest
  rw [← sum_erase_add _ _ hb,Nat.add_mul,one_mul] at mass
  have hcard := card_pos.mpr (show L.Nonempty from ⟨b,hb⟩)
  have e : L.card*base = (L.card-1)*base + base := by
    rw [← Nat.succ_mul,show (L.card-1).succ = L.card by omega]
  have hd := low b hb
  obtain ⟨q,hq⟩ := dvd b hb
  have hpos := pos b hb
  have hone : q = 1 := by
    by_contra h
    have hn : q ≠ 0 := by intro hz; rw [hz,mul_zero] at hq; omega
    have := Nat.mul_le_mul_left (d b) (show 2 ≤ q by omega)
    omega
  rw [hq,hone,mul_one]

/-- For each coordinate, f is the product of the distinct incident
primes. The lower bound and divisibility imply the row capacity. -/
theorem incidence_rigidity (L : Finset β) (S : Finset ℕ) (size : β → ℕ)
    (m f : β → ℕ → ℕ) {B : ℕ} (hb : 1 < B)
    (pos : ∀ b ∈ L, 0 < size b)
    (total : ∀ j ∈ S, ∑ b ∈ L, m b j = L.card)
    (lower : ∀ b ∈ L, ∀ j ∈ S, B^(m b j * 2^j) ≤ f b j)
    (dvd : ∀ b ∈ L, (∏ j ∈ S, f b j) ∣ size b)
    (mass : ∑ b ∈ L, size b < B^(exponent S + 1)) :
    ∀ b ∈ L, ∀ j ∈ S, m b j = 1 := by
  apply dyadic_rigidity L S m total
  intro b h
  have he : B^(∑ j ∈ S, m b j * 2^j) ≤ size b := by
    rw [← prod_pow_eq_pow_sum]
    exact (prod_le_prod' (lower b h)).trans (Nat.le_of_dvd (pos b h) (dvd b h))
  have hu := single_le_sum (f := size) (fun _ _ => Nat.zero_le _) h
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hb).mp
    (lt_of_le_of_lt (he.trans hu) mass))

/-- Incidence sets list the values whose primes divide the cycle.
Given their product divisibility and column totals, the two mass bounds
force every cycle to encode a row with no residual factor. -/
theorem valid_rows {α : Type} [Nonempty α] (L : Finset β) (S : Finset ℕ)
    (size : β → ℕ) (p : ℕ × α → ℕ) (lo : ℕ → ℕ) (hits : β → ℕ → Finset α)
    {B : ℕ} (hb : 1 < B) (pos : ∀ b ∈ L, 0 < size b)
    (total : ∀ j ∈ S, ∑ b ∈ L, (hits b j).card = L.card)
    (low : ∀ j ∈ S, B^(2^j) ≤ lo j) (labels : ∀ j ∈ S, ∀ a, lo j ≤ p (j,a))
    (dvd : ∀ b ∈ L, (∏ j ∈ S, ∏ a ∈ hits b j, p (j,a)) ∣ size b)
    (cap : ∑ b ∈ L, size b < B^(exponent S + 1))
    (mass : ∑ b ∈ L, size b < (L.card+1)*floorProduct lo S) :
    ∃ x : β → ℕ → α, ∀ b ∈ L, size b = code p S (x b) ∧
      ∀ j ∈ S, hits b j = {x b j} := by
  classical
  let f := fun b j => ∏ a ∈ hits b j, p (j,a)
  have one := incidence_rigidity L S size (fun b j => (hits b j).card) f hb pos total
    (by
      intro b h j hj
      rw [mul_comm,pow_mul,← Finset.prod_const]
      exact prod_le_prod' fun a _ => (low j hj).trans (labels j hj a)) dvd cap
  have ex (b : β) (j : ℕ) : ∃ a : α, b ∈ L → j ∈ S → hits b j = {a} := by
    by_cases h : b ∈ L ∧ j ∈ S
    · obtain ⟨a,ha⟩ := card_eq_one.mp (one b h.1 j h.2)
      exact ⟨a,fun _ _ => ha⟩
    · exact ⟨Classical.arbitrary α,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose x hx using ex
  have e (b) (h : b ∈ L) : (∏ j ∈ S, f b j) = code p S (x b) := by
    apply prod_congr rfl
    intro j hj
    simp [f,hx b j h hj]
  have eq := exact_of_mass L size (fun b => code p S (x b)) _ pos
    (fun b h => by change code p S (x b) ∣ size b; rw [← e b h]; exact dvd b h)
    (fun b _ => prod_le_prod' fun j hj => labels j hj (x b j)) mass
  exact ⟨x,fun b h => ⟨eq b h,fun j hj => hx b j h hj⟩⟩

end GraphCounts.Decode.Row
