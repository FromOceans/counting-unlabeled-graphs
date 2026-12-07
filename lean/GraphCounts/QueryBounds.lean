import GraphCounts.JointMarks

/-! Uniform query bounds for a fixed number of marks. A polynomial here
is an expression over ℕ built from constants, the variable, + and ×. -/
namespace GraphCounts.Mark.Joint
open Finset

inductive NatPolynomial : (ℕ → ℕ) → Prop
  | const (c : ℕ) : NatPolynomial (fun _ => c)
  | var : NatPolynomial (fun x => x)
  | add {f g} : NatPolynomial f → NatPolynomial g → NatPolynomial (fun x => f x + g x)
  | mul {f g} : NatPolynomial f → NatPolynomial g → NatPolynomial (fun x => f x * g x)

theorem NatPolynomial.square {f} (hf : NatPolynomial f) : NatPolynomial (fun x => f x ^ 2) := by
  simp only [sq]
  exact hf.mul hf

theorem NatPolynomial.comp {f g} (hf : NatPolynomial f) (hg : NatPolynomial g) :
    NatPolynomial (fun x => f (g x)) := by
  induction hf with
  | const c => exact .const c
  | var => exact hg
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

def nextSize (r : ℕ) :=
  let p := Plan.make r r r
  r + (r+1)*(p.x+p.B)

def bound : ℕ → ℕ → ℕ
  | 0, r => 64*(r+1)^2 + 2*r
  | k+1, r => bound k (nextSize r)

theorem next_poly : NatPolynomial nextSize := by
  have v := NatPolynomial.var
  have H := v.mul v
  have δ := v.add H
  have B := (NatPolynomial.const 32).mul ((H.add δ).add (.const 1))
  have S := (v.mul B).add δ
  have t := (NatPolynomial.const 32).mul (((((S.add B).add v).add δ).add v).add (.const 1))
  have x := (NatPolynomial.const 64).mul ((t.add (.const 1)).square)
  exact v.add ((v.add (.const 1)).mul (x.add B))

theorem bound_poly (k : ℕ) : NatPolynomial (bound k) := by
  induction k with
  | zero =>
    have v := NatPolynomial.var
    exact ((NatPolynomial.const 64).mul ((v.add (.const 1)).square)).add ((.const 2 : NatPolynomial _).mul v)
  | succ k ih => exact ih.comp next_poly

theorem next_le {n c d r : ℕ} (hn : n ≤ r) (hc : c ≤ r) (hd : d ≤ r)
    (j : Fin ((Plan.make n c d).B+1)) :
    (Plan.make n c d).N j ≤ nextSize r ∧ (Plan.make n c d).C j ≤ nextSize r ∧ r ≤ nextSize r := by
  let p := Plan.make n c d
  let q := Plan.make r r r
  have hH : p.H ≤ q.H := Nat.mul_le_mul hd hc
  have hδ : p.δ ≤ q.δ := Nat.add_le_add hn hH
  have hB : p.B ≤ q.B := Nat.mul_le_mul_left 32 (Nat.add_le_add_right (Nat.add_le_add hH hδ) 1)
  have hS : p.S ≤ q.S := Nat.add_le_add (Nat.mul_le_mul hd hB) hδ
  have ht : p.t ≤ q.t := Nat.mul_le_mul_left 32 (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS hB) hd) hδ) hc) 1)
  have hx : p.x ≤ q.x :=
    Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right ht 1) 2)
  have hj : j.val ≤ p.B := Nat.le_of_lt_succ j.isLt
  have hC : p.C j ≤ q.x+q.B := Nat.add_le_add hx (hj.trans hB)
  have hy := Nat.mul_le_mul (show d ≤ r+1 by omega) ((Nat.sub_le (p.C j) c).trans hC)
  have hz := Nat.le_mul_of_pos_left (q.x+q.B) (show 0 < r+1 by omega)
  change n+d*(p.C j-c) ≤ r+(r+1)*(q.x+q.B) ∧ p.C j ≤ r+(r+1)*(q.x+q.B) ∧
    r ≤ r+(r+1)*(q.x+q.B)
  omega

theorem query_le {L : List ℕ} {n c r i : ℕ} (hn : n ≤ r) (hc : c ≤ r)
    (hl : ∀ d ∈ L, d ≤ r) (hi : i ∈ queries L n c) : i ≤ bound L.length r := by
  induction L generalizing n c r with
  | nil =>
    rw [queries] at hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (query_bound n c j).trans (Nat.add_le_add
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2))
      (Nat.mul_le_mul_left 2 hn))
  | cons d L ih =>
    rw [queries] at hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hN,hC,hr⟩ := next_le hn hc hd j
    exact ih hN hC (fun a ha => (ht a ha).trans hr) hj

theorem query_card {L : List ℕ} {n c r : ℕ} (hn : n ≤ r) (hc : c ≤ r)
    (hl : ∀ d ∈ L, d ≤ r) : (queries L n c).card ≤ bound L.length r + 1 := by
  rw [← card_range (bound L.length r + 1)]
  exact card_le_card fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (query_le hn hc hl hi))

end GraphCounts.Mark.Joint
