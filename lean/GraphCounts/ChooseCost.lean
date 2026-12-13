import GraphCounts.ArithmeticCost

/-! An explicit trace of the factorial implementation of binomial coefficients.
Guard evaluation and list allocation are outside the arithmetic cost. -/
namespace GraphCounts.Arithmetic
open Mark.Joint
variable {n k r : ℕ}

def chooseTrace (n k : ℕ) : ℕ × List Event :=
  if k ≤ n then
    let sub : Event := ⟨.sub,n,k⟩
    let a := factorialTrace n
    let b := factorialTrace k
    let c := factorialTrace sub.out
    let mul : Event := ⟨.mul,b.1,c.1⟩
    let div : Event := ⟨.div,a.1,mul.out⟩
    (div.out,div::mul::(a.2 ++ b.2 ++ c.2 ++ [sub]))
  else (0,[])

theorem choose_out (n k : ℕ) : (chooseTrace n k).1 = fastChoose n k := by
  simp only [chooseTrace,fastChoose]
  split <;> simp [Event.out,Op.eval,factorial_out]

theorem choose_length (n k : ℕ) : (chooseTrace n k).2.length ≤ 2*n+3 := by
  unfold chooseTrace
  split <;> simp [Event.out,Op.eval,factorialTrace,product_length]
  omega

theorem small_scalar (hn : n ≤ r) : n ≤ 2^(r*r+r*r) := by
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

theorem choose_fits (hn : n ≤ r) (k : ℕ) : Fits (r*r+r*r) (chooseTrace n k).2 := by
  unfold chooseTrace
  split
  · rename_i hk
    have hc := (Nat.sub_le n k).trans hn
    have hb := hk.trans hn
    have le : r*r ≤ r*r+r*r := Nat.le_add_right _ _
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have a := Mark.fact_bits hn
    have b := Mark.fact_bits hb
    have c := Mark.fact_bits hc
    have l := (factorial_fits hn).mono le
    have m := (factorial_fits hb).mono le
    have s := (factorial_fits hc).mono le
    have t : Fits (r*r+r*r) [⟨.sub,n,k⟩] := by
      intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨small_scalar hn,small_scalar hb⟩
    simp only [Event.out,Op.eval,factorial_out]
    have rest : Fits (r*r+r*r) ((factorialTrace n).2 ++ (factorialTrace k).2 ++
        (factorialTrace (n-k)).2 ++ [⟨.sub,n,k⟩]) := by
      simp only [fits_append]
      exact ⟨⟨⟨l,m⟩,s⟩,t⟩
    simp only [Fits,List.forall_mem_cons]
    exact ⟨⟨a.trans pow,Mark.mul_bits b c⟩,⟨b.trans pow,c.trans pow⟩,rest⟩
  · simp [Fits]

def chooseBudget (r : ℕ) := (2*r+3)*charge (r*r+r*r)

theorem choose_budget_poly : NatPolynomial chooseBudget := by
  have v := NatPolynomial.var
  have b := v.mul v
  exact (((NatPolynomial.const 2).mul v).add (.const 3)).mul
    (charge_poly.comp (b.add b))

theorem choose_cost (hn : n ≤ r) (k : ℕ) : cost (chooseTrace n k).2 ≤ chooseBudget r :=
  (cost_le (choose_fits hn k)).trans
    (Nat.mul_le_mul_right _ ((choose_length n k).trans (by omega)))

end GraphCounts.Arithmetic
