import GraphCounts.FinalFormula

/-! Compute all sample and weight constants before reading any answers. -/
namespace GraphCounts.Register.Formula
open Arithmetic Arithmetic.Scalar
variable {ι : Type}

def sample (n d : ℕ) (i : ι) : Formula ι :=
  if d = 0 then .input i else
  let b := bin .sub (pairs (lit n)) (bin .mul (lit n) (lit d))
  let a := op .mul (const (fact (lit n))) (.input i)
  op .mod (op .div a (const (Scalar.shift b))) (const (Scalar.shift (lit n)))

theorem sample_code (n d : ℕ) (i : ι) : (sample n d i).emit = Code.sampleCode n d i := by
  unfold sample Code.sampleCode
  split <;> rfl

theorem sample_fee (n d : ℕ) (i : ι) (v : ℕ) :
    (sample n d i).fee ≤ cost (sampleTrace n d v).2 := by
  unfold sample sampleTrace
  split
  · exact le_rfl
  · simp only [fee,Scalar.shift,fact,pairs,power,bin,lit,Event.out,Op.eval,
      choose_out,fastChoose_eq,cost,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil]
    omega

def scale (n d : ℕ) : Formula Unit :=
  let a := Scalar.shift (pairs (lit n))
  let b := Scalar.shift (bin .mul (lit n) (lit d))
  op .div (op .mul (.input ()) (const a)) (const b)

theorem scale_code (n d : ℕ) : (scale n d).emit = Code.scaleCode n d := rfl

theorem scale_fee (n d y : ℕ) : (scale n d).fee ≤ cost (rescale n d y).2 := by
  simp only [scale,fee,Scalar.shift,pairs,power,bin,lit,rescale,Event.out,Op.eval,
    choose_out,fastChoose_eq,cost,List.map_append,List.sum_append,List.map_cons,
    List.sum_cons,List.map_nil,List.sum_nil]
  omega

end GraphCounts.Register.Formula
