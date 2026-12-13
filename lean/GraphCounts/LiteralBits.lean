import GraphCounts.DirectProfile

/-! Convert a literal to low-order-first bits using two traced operations
per output bit. Zero has the empty representation. -/
namespace GraphCounts.Flat
open Arithmetic Binary

def encode (n : ℕ) : Word × List Event :=
  if n = 0 then ([],[]) else
    let b : Event := ⟨.mod,n,2⟩
    let q : Event := ⟨.div,n,2⟩
    let tail := encode q.out
    (decide (b.out = 1)::tail.1,b::q::tail.2)
termination_by n
decreasing_by simp only [Event.out,Op.eval]; omega

theorem encode_spec (n : ℕ) :
    (encode n).1 = n.bits ∧ (encode n).2.length = 2*n.bits.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 0
    · subst n
      rw [encode]
      simp
    obtain ⟨a,b⟩ := ih (n/2) (by omega)
    rw [encode,if_neg e]
    simp only [Event.out,Op.eval,a,List.length_cons,b]
    have c : n.bits = decide (n%2 = 1)::(n/2).bits := by
      by_cases t : n%2 = 0
      · have p := Nat.bit0_bits (n/2) (by omega)
        rw [show 2*(n/2) = n by omega] at p
        simpa [t] using p
      · have p := Nat.bit1_bits (n/2)
        rw [show 2*(n/2)+1 = n by omega] at p
        simpa [show n%2 = 1 by omega] using p
    rw [c,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem encode_fits {n r : ℕ} (h : n ≤ 2^r) (p : 2 ≤ 2^r) :
    Fits r (encode n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [encode]
    split
    · simp [Fits]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|m
      · exact ⟨h,p⟩
      · exact ⟨h,p⟩
      · exact ih (n/2) (by omega) (by omega) x m

theorem encode_charge {n r : ℕ} (h : n.bits.length ≤ r) :
    cost (encode n).2 ≤ 2*n.bits.length*charge (r+2) := by
  have v : n ≤ 2^(r+2) := by
    have t := value_lt n.bits
    rw [of_nat] at t
    exact t.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have w : 2 ≤ 2^(r+2) := by have := Nat.lt_two_pow_self (n := r+2); omega
  have a := cost_le (encode_fits v w)
  rw [(encode_spec n).2] at a
  exact a

end GraphCounts.Flat
