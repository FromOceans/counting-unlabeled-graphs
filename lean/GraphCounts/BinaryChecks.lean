import GraphCounts.BitProfile

/-! Executable regression checks, independent of the proof statements.
The range includes zero divisors and underflow in subtraction. -/
namespace GraphCounts.BinaryChecks
open Binary Stack Register Register.Code

private def checkPair (x y : ℕ) :=
  [Arithmetic.Op.add,.sub,.mul,.div,.mod].all fun op =>
    Binary.run op x.bits y.bits == (op.eval x y).bits

#guard (List.range 40).all fun i => (List.range 40).all fun j => checkPair i j

private def quotient : Code (Fin 2) Unit :=
  binary .div (binary .mul (get 0) (get 1)) (lit 3)

#guard execute (lower Fin.val () quotient).pack (inputs ![19,12]) == (76 : ℕ).bits

-- Samples of x² at x = 2, 3, 4. Its binomial coefficients are 0, 1, 2.
private def squareRow (i : Fin 3) :=
  execute (lower Fin.val i (newton 2 2)).pack (inputs ![4,9,16])

#guard (List.finRange 3).map squareRow == [0,1,2].map Nat.bits

-- The degree-zero branch reads only a(0).
#guard execute (lower Fin.val () (weightCode 0 0)).pack (inputs ![1]) == [true]

end GraphCounts.BinaryChecks
