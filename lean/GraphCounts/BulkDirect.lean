import GraphCounts.BulkExecutable

/-! No oracle is used here. At the full budget the same dynamic program
computes the exact graph count. All columns use one common cache. -/
namespace GraphCounts.BitLayer.BulkDP
open Finset Excess

def column (I : List ℕ) (n d i : ℕ) : Job := fun M =>
  if d < i ∧ i ≤ n then
    let k := i-d
    let p := cachedSolve I i k n (I.map (fun _ => 0)) M
    (Nat.fast_choose n i * (p.1 / 2^k.choose 2),p.2)
  else (0,M)

theorem column_ok {I : List ℕ} {n d : ℕ} (m : Menu n I) (hd : 1 ≤ d) (i : ℕ) :
    Gives (column I n d i) (n.choose i * Short.reduced d i) := by
  intro M h
  rw [column]
  split
  · next t =>
    have u := cachedSolve_ok m.lower i (i-d) n (I.map (fun _ => 0)) _ h
    refine ⟨?_,u.2⟩
    dsimp only
    rw [u.1,solve_ok m.unique m.lower _ _ _ (fun _ => 0),← Nat.choose_eq_fast_choose]
    have a := correspondence m d (i-d)
    rw [bulk_full (by omega),Nat.add_sub_of_le t.1.le] at a
    rw [← a,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · next t =>
    refine ⟨?_,h⟩
    by_cases a : i ≤ d
    · rw [Factored.reduced_vanish hd a,mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < i),zero_mul]

def chunk (I : List ℕ) (n d : ℕ) : Job := fun M =>
  if d = 0 then (2^(n.choose 2),M)
  else
    let p := series (column I n d) (2*d+1) M
    (2^skip d * p.1 * 2^(n.choose 2) / 2^(n*d),p.2)

theorem chunk_ok {I : List ℕ} {n : ℕ} (m : Menu n I) (d : ℕ) :
    Gives (chunk I n d) (weight n d) := by
  intro M h
  have e := scale_normalized n d
  rw [chunk]
  split
  · next t =>
    subst d
    rw [normalized_zero] at e
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    rw [show a 0 = 1 by omega,one_mul,Nat.mul_zero,pow_zero,mul_one] at e
    exact ⟨e,h⟩
  · next t =>
    have g := series_ok (2*d+1) (column_ok m (by omega : 1 ≤ d)) _ h
    refine ⟨?_,g.2⟩
    change 2^skip d * (series (column I n d) (2*d+1) M).1 * _ / _ = _
    rw [g.1,← binEval,Short.eval_eq,e,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

def compute (I : List ℕ) (n : ℕ) := series (chunk I n) (n+1) ∅
def direct (n : ℕ) := (compute (order n) n).1 / n.factorial

theorem compute_ok {I : List ℕ} {n : ℕ} (m : Menu n I) :
    (compute I n).1 = n.factorial * a n := by
  rw [grouped]
  exact (series_ok (n+1) (chunk_ok m) _ fresh).1

theorem direct_ok (n : ℕ) : direct n = a n := by
  rw [direct,compute_ok (order_menu n),Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

end GraphCounts.BitLayer.BulkDP
