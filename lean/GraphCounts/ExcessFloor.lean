import GraphCounts.HighTerms

/-! At the opposite end of a column the same list budget suffices.
Retain just lengths two and three in the prime projection and expand
the squares about the histogram with k-r transpositions and r triples. -/
namespace GraphCounts.BitLayer.Excess
open Finset Decode
open Extremal (primes freq diagonal)

theorem freq_ge {p : ℕ} (a : p.Prime) (L : List ℕ) : L.count p ≤ freq L p := by
  induction L with
  | nil => simp [freq]
  | cons x L ih =>
    simp only [List.count_cons,beq_iff_eq,Extremal.freq_cons]
    by_cases e : x = p
    · rw [e,a.minFac_eq,if_pos rfl]
      omega
    · rw [if_neg e]
      omega

theorem two_squares {L : List ℕ} {d : ℕ} (u : ∀ x ∈ L, 2 ≤ x)
    (s : L.sum = d+L.length) :
    L.length^2+(L.count 2)^2+2*(L.count 3)^2 ≤ G L L := by
  have v (x : ℕ) (h : x ∈ L) : 2 ≤ x ∧ x ≤ d+2+1 := by
    have := Extremal.cycle_bounds u s x h
    omega
  have sub : ({2,3} : Finset ℕ) ⊆ primes (d+2) := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_three⟩
  have t : (∑ p ∈ ({2,3} : Finset ℕ), (p-1)*(freq L p)^2) ≤ diagonal (d+2) L :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)),sum_singleton] at t
  norm_num at t
  nlinarith only [t,Extremal.projection v,Nat.pow_le_pow_left (freq_ge Nat.prime_two L) 2,
    Nat.pow_le_pow_left (freq_ge Nat.prime_three L) 2]

def baseFloor (k r : ℕ) := (k-r+1).choose 2 + r^2

theorem low_stability {L : List ℕ} {k r : ℕ} (u : ∀ x ∈ L, 2 ≤ x)
    (a : L.length = k) (s : L.sum = 2*k+r) (b : 5*r ≤ k) :
    baseFloor k r + (k-3*r)*waste L ≤ energy L - k.choose 2 := by
  have g := two_squares u (d := k+r) (by omega)
  rw [← energy_eq,a] at g
  have p := Extremal.parity_floor u
  rw [a] at p
  let U := long L - L.count 3
  have w := waste_eq u
  rw [show extra L = r by unfold extra; omega] at w
  have m : L.count 3 + L.count 2 ≤ L.length := by
    clear g p w u a s
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.count_cons,List.length_cons,beq_iff_eq]
      split_ifs <;> omega
  have x : L.count 2 = k-r + U + waste L := by unfold U long at *; omega
  have y : r = L.count 3 + 2*U + waste L := by unfold U long at *; omega
  have e : 2*(baseFloor k r + (k-3*r)*waste L + k.choose 2) ≤ 2*energy L := by
    unfold baseFloor
    have j : k-r+3*r = k+2*r := by omega
    have q := Nat.sub_add_cancel (show 3*r ≤ k by omega)
    rw [x] at g p
    nlinarith only [g,p,two_choose k,two_choose (k-r+1),Nat.zero_le U,Nat.zero_le (waste L),
      Nat.zero_le ((U+waste L)^2),Nat.zero_le ((2*U+waste L)^2),
      congrArg (fun n => n*(r+L.count 3)) y,
      congrArg (fun n => n*(2*U+waste L)) y,
      Nat.mul_le_mul_right U (show 4*r ≤ k-r by omega),
      congrArg (fun n => n*waste L) q,congrArg (fun n => n*waste L) j]
  omega

end GraphCounts.BitLayer.Excess
