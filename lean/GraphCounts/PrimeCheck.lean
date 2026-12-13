import GraphCounts.FilterProfile

/-! Bit-sensitive charges for elementary primality tests and scans.
The bound pays for all candidates, including those after a success. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint

def Check.neg (c : Check) : Check := ⟨!c.ok,c.fee+1⟩

theorem Check.Bounded.neg {ι : Type} {R : ι → ℕ} {c : ι → Check} (h : Check.Bounded R c) :
    Check.Bounded R (fun i => (c i).neg) := by
  obtain ⟨P,hP,b⟩ := h
  exact ⟨_,hP.add (.const 1),fun i => Nat.add_le_add_right (b i) 1⟩

def divisorCheck (x i : ℕ) :=
  ((Check.le (lit 2) (lit i)).both
    (Check.eq (bin .mod (lit x) (lit i)) (lit 0))).neg

def primeCheck (x : ℕ) :=
  (Check.le (lit 2) (lit x)).both (Check.all (divisorCheck x) (List.range x))

theorem prime_ok (x : ℕ) : (primeCheck x).ok = Trial.prime x := by
  apply Bool.eq_iff_iff.mpr
  simp only [primeCheck,Trial.prime,Check.both,Bool.and_eq_true,Check.all_ok,
    List.all_eq_true,divisorCheck,Check.neg,Check.eq,Check.le,Check.test,lit,bin,Event.out,Op.eval]
  simp

structure PairInput where
  r : ℕ
  x : ℕ
  y : ℕ
  hx : x ≤ r
  hy : y ≤ r

theorem divisor_bound : Check.Bounded PairInput.r (fun a => divisorCheck a.x a.y) := by
  have x := scalar PairInput.hx
  have y := scalar PairInput.hy
  exact ((Check.test_bound (fun a b => decide (a ≤ b)) (constant 2) y).both
    (Check.test_bound (fun a b => decide (a = b)) (x.bin y .mod) (constant 0))).neg

theorem prime_bound :
    ∃ P, NatPolynomial P ∧ ∀ {x r}, x ≤ r → (primeCheck x).fee ≤ P r := by
  obtain ⟨P,hP,a⟩ := divisor_bound
  obtain ⟨Q,hQ,b⟩ := Check.test_bound (fun a b => decide (a ≤ b))
    (constant 2) (scalar PairInput.hx)
  have c := (NatPolynomial.const 1).add (NatPolynomial.var.mul (hP.add (.const 1)))
  refine ⟨_,(hQ.add c).add (.const 1),?_⟩
  intro x r h
  have each (i) (hi : i ∈ List.range x) : (divisorCheck x i).fee ≤ P r :=
    a ⟨r,x,i,h,(List.mem_range.mp hi).le.trans h⟩
  have z := Check.all_fee (f := divisorCheck x) _ each
  rw [List.length_range] at z
  exact Nat.add_le_add_right (Nat.add_le_add (b ⟨r,x,x,h,h⟩)
    (z.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 1))) 1

def tagCheck (m x : ℕ) := (primeCheck x).both (Check.lt (lit m) (lit x))

def tagRun (m : ℕ) :=
  let rows := (List.range (2*m+1)).map fun x => (x,tagCheck m x)
  (((rows.filter fun a => a.2.ok).map Prod.fst).headD 0,
    (rows.map fun a => a.2.fee).sum)

theorem tag_val (m : ℕ) : (tagRun m).1 = nextTag m := by
  rw [← Trial.tag_eq,Trial.tag]
  simp only [tagRun,List.filter_map,List.map_map,Function.comp_def,tagCheck,Check.both,
    prime_ok,Check.lt,Check.test,lit]
  rw [show (fun x : ℕ => x) = id from rfl,List.map_id]

theorem tag_bound :
    ∃ P, NatPolynomial P ∧ ∀ {m r}, 2*m+1 ≤ r → (tagRun m).2 ≤ P r := by
  obtain ⟨P,hP,a⟩ := prime_bound
  obtain ⟨Q,hQ,b⟩ := Check.test_bound (fun x y => decide (x < y))
    (scalar PairInput.hx) (scalar PairInput.hy)
  refine ⟨_,NatPolynomial.var.mul ((hP.add hQ).add (.const 1)),?_⟩
  intro m r h
  have each (x) (hx : x ∈ List.range (2*m+1)) :
      (tagCheck m x).fee ≤ P r + Q r + 1 := by
    have t := (List.mem_range.mp hx).le.trans h
    exact Nat.add_le_add_right (Nat.add_le_add (a t) (b ⟨r,m,x,by omega,t⟩)) 1
  simp only [tagRun,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ List.nodup_range]
  apply (Finset.sum_le_sum (fun x hx => each x (List.mem_toFinset.mp hx))).trans
  rw [Finset.sum_const,List.toFinset_card_of_nodup List.nodup_range,
    List.length_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

end GraphCounts.Arithmetic
