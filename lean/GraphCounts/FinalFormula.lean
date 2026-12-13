import GraphCounts.MarkedFormula

/-! Literal generation for histogram digits, normalization and final division. -/
namespace GraphCounts.Register.Formula
open Arithmetic Arithmetic.Scalar Decode

def digit (n c t f i : ℕ) : Formula Unit :=
  let scale := bin .mul (fact (lit n)) (power (lit t) (lit c))
  let e := bin .mul (bin .div (lit t) (lit 2))
    (bin .sub (bin .mul (lit 2) (lit c)) (lit f))
  let den := bin .mul (fact (bin .mul (lit t) (lit n))) (Scalar.shift e)
  let radix := Scalar.shift (lit t)
  op .mod (op .div (op .div (op .mul (.input ()) (const scale)) (const den))
    (const (power radix (lit i)))) (const radix)

theorem digit_code (n c t f i : ℕ) : (digit n c t f i).emit = Code.digitCode n c t f i := rfl

theorem digit_eval (n c t f i : ℕ) (v : Unit → ℕ) :
    eval v (digit n c t f i) = digitRun n c t f i (v ()) := rfl

variable {k : ℕ} (n : Fin k → ℕ) (u : Target k) (Z : ℕ)

def normal : Formula Unit :=
  let a := fixedProd (fun j => bin .mul (fact (lit (n j)))
    (power (lit (groupScale (tagsFor n) j)) (lit (u.cycles j)))) (indices k)
  let b := fixedProd (fun j => fact (lit (n j))) (indices k)
  let t := op .div (op .mul (.input ()) (const a)) (const (fact (lit (planSize n))))
  op .div (op .mul t (const (lit Z))) (const b)

theorem normal_code : (normal n u Z).emit = Code.normalizeCode n u Z := by
  simp only [normal,emit,Code.normalizeCode,fixed_val]
  rfl

theorem normal_eval (v : Unit → ℕ) : eval v (normal n u Z) =
    normalizeRun n u.cycles (fun j => groupScale (tagsFor n) j) (planSize n) (v ()) Z := rfl

def divide (m : ℕ) : Formula Unit :=
  op .div (.input ()) (const (power (fact (lit m)) (lit 6)))

theorem divide_code (m : ℕ) : (divide m).emit = Code.finishCode m := rfl

theorem divide_eval (m : ℕ) (v : Unit → ℕ) :
    eval v (divide m) = finish m (v ()) := rfl

end GraphCounts.Register.Formula
