import GraphCounts.TestProfile

/-! Check the raw matrix before turning a box into a target. -/
namespace GraphCounts.Filter
open Arithmetic Decode Decode.Row Mark.Joint Finset
variable {k r : ℕ}

def symmetry (x : RawBox k r) :=
  Check.all (fun i => Check.all (fun j =>
    Check.eq (Scalar.lit (x.2.2.2 i j).val) (Scalar.lit (x.2.2.2 j i).val))
    (indices k)) (indices k)

theorem symmetry_ok (x : RawBox k r) :
    (symmetry x).ok = true ↔ ∀ i j, x.2.2.2 i j = x.2.2.2 j i := by
  simp only [symmetry,Check.all_ok,Check.eq,Check.test,Scalar.lit,decide_eq_true_eq,
    indices,List.mem_finRange,true_implies,Fin.ext_iff]

def symRow (k r : ℕ) := 1+k*(Arithmetic.charge (r*r)+1)
def symCap (k r : ℕ) := 1+k*(symRow k r+1)

theorem sym_poly (k : ℕ) : NatPolynomial (symCap k) := by
  have x := NatPolynomial.var
  have u := NatPolynomial.const 1
  have a := NatPolynomial.const k
  have s := u.add (a.mul ((charge_poly.comp (x.mul x)).add u))
  exact u.add (a.mul (s.add u))

theorem symmetry_fee (x : RawBox k r) : (symmetry x).fee ≤ symCap k r := by
  let f := fun i j => Check.eq (Scalar.lit (x.2.2.2 i j).val) (Scalar.lit (x.2.2.2 j i).val)
  have len : (indices k).length = k := by simp [indices]
  have row (i : Fin k) (_ : i ∈ indices k) : (Check.all (f i) (indices k)).fee ≤ symRow k r := by
    have each (j : Fin k) (_ : j ∈ indices k) : (f i j).fee ≤ Arithmetic.charge (r*r) :=
      compare_fee (Nat.le_of_lt_succ (x.2.2.2 i j).isLt) (Nat.le_of_lt_succ (x.2.2.2 j i).isLt)
    exact (Check.all_fee (f := f i) _ each).trans (by rw [len]; exact le_rfl)
  exact (Check.all_fee (f := fun i => Check.all (f i) (indices k)) _ row).trans
    (by rw [len]; exact le_rfl)

def symFees (k r : ℕ) := ∑ x : RawBox k r, (symmetry x).fee

theorem sym_bound (k r : ℕ) : symFees k r ≤ boxBound k r * symCap k r := by
  apply (sum_le_sum (fun x _ => symmetry_fee x)).trans
  rw [sum_const,card_univ,smul_eq_mul,← Enumeration.boxes_length,Enumeration.length]

end GraphCounts.Filter
