import GraphCounts.RemainderLoss

/-! A lower bound for the reduced exponent by projection to prime divisors.
The multiplicity of a prime counts cycles assigned to it, not all multiples. -/
namespace GraphCounts.BitLayer.Extremal
open Finset Decode

def primes (d : ℕ) := (range (d+2)).filter Nat.Prime
def freq (L : List ℕ) (p : ℕ) := (L.map Nat.minFac).count p
def diagonal (d : ℕ) (L : List ℕ) :=
  ∑ p ∈ primes d, (p-1)*(freq L p)^2

theorem freq_cons (L : List ℕ) (p x : ℕ) :
    freq (x::L) p = freq L p + if x.minFac = p then 1 else 0 := by
  simp [freq,List.count_cons]

theorem aggregate {d : ℕ} {L : List ℕ} (u : ∀ x ∈ L, 2 ≤ x ∧ x ≤ d+1)
    (f : ℕ → ℕ) :
    (∑ p ∈ primes d, f p * freq L p) = (L.map (fun x => f x.minFac)).sum := by
  induction L with
  | nil => simp [freq]
  | cons x L ih =>
    obtain ⟨⟨hx,b⟩,ht⟩ := List.forall_mem_cons.mp u
    have t : x.minFac ∈ primes d := mem_filter.mpr
      ⟨mem_range.mpr (by have := Nat.minFac_le (show 0 < x by omega); omega),
        Nat.minFac_prime (by omega)⟩
    simp only [freq_cons,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
      sum_ite_eq,if_pos t,ih ht,List.map_cons,List.sum_cons,add_comm]

theorem row_lower {x : ℕ} {L : List ℕ} (a : 2 ≤ x) (h : ∀ y ∈ L, 2 ≤ y) :
    L.length + (x.minFac-1)*freq L x.minFac ≤ F x L := by
  induction L with
  | nil => simp [freq,F]
  | cons y L ih =>
    obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp h
    have i := ih ht
    change _ ≤ x.gcd y + F x L
    rw [List.length_cons,freq_cons,mul_add]
    have v := Nat.gcd_pos_of_pos_left y (show 0 < x by omega)
    split
    · next e =>
        have r : x.minFac ∣ y := e ▸ Nat.minFac_dvd y
        have := Nat.le_of_dvd v (Nat.dvd_gcd (Nat.minFac_dvd x) r)
        rw [mul_one]
        omega
    · rw [mul_zero]; omega

theorem projection {d : ℕ} {L : List ℕ} (u : ∀ x ∈ L, 2 ≤ x ∧ x ≤ d+1) :
    L.length^2 + diagonal d L ≤ G L L := by
  let f := fun p => (p-1)*freq L p
  have aux (R : List ℕ) (h : ∀ x ∈ R, 2 ≤ x) :
      R.length*L.length + (R.map (fun x => f x.minFac)).sum ≤ G L R := by
    induction R with
    | nil => simp [G,F]
    | cons x R ih =>
      obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
      have i := ih ht
      rw [G_cons,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      have g := row_lower hx (L := L) (fun y hy => (u y hy).1)
      unfold f at *
      omega
  have v := aux L (fun x hx => (u x hx).1)
  rw [← aggregate u f] at v
  simpa only [diagonal,f,sq,mul_assoc] using v

theorem cycle_bounds {L : List ℕ} {d : ℕ} (h : ∀ x ∈ L, 2 ≤ x)
    (s : L.sum = d+L.length) : ∀ x ∈ L, 2 ≤ x ∧ x ≤ d+1 := by
  induction L generalizing d with
  | nil => simp
  | cons y L ih =>
    obtain ⟨hy,ht⟩ := List.forall_mem_cons.mp h
    have g := Taper.twos L ht
    have := List.count_le_length (a := 2) (l := L)
    rw [List.sum_cons,List.length_cons] at s
    refine List.forall_mem_cons.mpr ⟨⟨hy,by omega⟩,?_⟩
    intro x hx
    have v := ih (d := d+1-y) ht (by omega) x hx
    omega

theorem parity_floor {L : List ℕ} (h : ∀ x ∈ L, 2 ≤ x) :
    oddCount L + L.count 2 ≤ L.length := by
  induction L with
  | nil => simp [oddCount]
  | cons x L ih =>
    have i := ih (List.forall_mem_cons.mp h).2
    change x%2 + oddCount L + _ ≤ _
    rw [List.count_cons,List.length_cons]
    by_cases e : x = 2
    · simp [e]; omega
    · simp [e]; omega

theorem reduced_lower {L : List ℕ} {d : ℕ} (h : ∀ x ∈ L, 2 ≤ x)
    (s : L.sum = d+L.length) :
    diagonal d L + (2*L.length-d) + 2*L.length.choose 2 ≤ 2*energy L := by
  have g := projection (cycle_bounds h s)
  rw [← energy_eq] at g
  nlinarith only [g, two_choose L.length, parity_floor h,
    show 2*L.length-d ≤ L.count 2 by have := Taper.twos L h; omega]

end GraphCounts.BitLayer.Extremal
