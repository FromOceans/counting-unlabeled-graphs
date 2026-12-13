import GraphCounts.SampleCost

/-! Arithmetic charges for recovering one weight from the graph sequence. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Finset

def rescale (n d y : ℕ) : ℕ × List Event :=
  let c := chooseTrace n 2
  let e : Event := ⟨.mul,n,d⟩
  let s := powerTrace 2 c.1
  let t := powerTrace 2 e.out
  let p : Event := ⟨.mul,y,s.1⟩
  let q : Event := ⟨.div,p.out,t.1⟩
  (q.out,q::p::e::(s.2 ++ t.2 ++ c.2))

theorem rescale_out (n d y : ℕ) :
    (rescale n d y).1 = y * 2^(n.choose 2) / 2^(n*d) := by
  simp only [rescale,Event.out,Op.eval,power_out,choose_out,fastChoose_eq]

def scaleBudget (r : ℕ) := (2*(r*r)+2*r+6)*charge (dotWidth r r r)

theorem scale_poly : NatPolynomial scaleBudget := by
  have v := NatPolynomial.var
  have t := NatPolynomial.const 2
  exact (((t.mul (v.mul v)).add (t.mul v)).add (.const 6)).mul
    (charge_poly.comp dotWidth_poly)

variable {n d r y : ℕ}

theorem scale_cost (hn : n ≤ r) (hd : d ≤ r)
    (hy : y * 2^(n.choose 2) ≤ 2^dotWidth r r r) :
    cost (rescale n d y).2 ≤ scaleBudget r := by
  have hc := Mark.choose_bits hn
  have he := Nat.mul_le_mul hn hd
  have le : r*r+r*r ≤ dotWidth r r r := by unfold dotWidth; omega
  have ll : r*r ≤ dotWidth r r r := by omega
  have b := (two_power_fit hc).mono ll
  have c := (two_power_fit he).mono ll
  have z := (choose_fits hn 2).mono le
  have rest := (fits_append _ _ _).mpr ⟨(fits_append _ _ _).mpr ⟨b,c⟩,z⟩
  have tiny : r ≤ 2^dotWidth r r r :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold dotWidth; omega))
  have fit : Fits (dotWidth r r r) (rescale n d y).2 := by
    simp only [rescale,Fits,List.forall_mem_cons,Event.out,Op.eval,power_out,
      choose_out,fastChoose_eq]
    exact ⟨⟨hy,Nat.pow_le_pow_right (by decide) (he.trans ll)⟩,
      ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans hy,
        Nat.pow_le_pow_right (by decide) (hc.trans ll)⟩,⟨hn.trans tiny,hd.trans tiny⟩,rest⟩
  apply (cost_le fit).trans
  apply Nat.mul_le_mul_right
  simp only [rescale,List.length_cons,List.length_append,Event.out,Op.eval,
    powerTrace,product_length,choose_out,fastChoose_eq]
  have := choose_length n 2
  omega

def weightRun (n d : ℕ) (v : Fin (2*d+1) → ℕ) : ℕ × ℕ :=
  let c := reconstruct (start d) (2*d) (normalized d v)
  let y := dot n id c.1 (2*d+1)
  let z := rescale n d y.1
  (z.1,(∑ i, cost (sampleTrace (query d i) d (v i)).2) + cost c.2 + cost y.2 + cost z.2)

theorem weight_out (n d : ℕ) (v : Fin (2*d+1) → ℕ) :
    (weightRun n d v).1 = recoverWeight n d v := by
  simp only [weightRun,rescale_out,dot_out,reconstruct_eq,normalized_eq,
    recoverWeight,fastEval,id]

def weightBudget (r : ℕ) :=
  (r+1)*sampleBudget r + newtonBudget r + dotBudget r + scaleBudget r

theorem weight_poly : NatPolynomial weightBudget :=
  (((((NatPolynomial.var.add (.const 1)).mul sample_poly).add newton_poly).add
    dotBudget_poly).add scale_poly)

theorem weight_cost (hn : n ≤ r) (hb : start d + 2*d ≤ r)
    {v : Fin (2*d+1) → ℕ} (hv : ∀ j, v j = a (query d j)) :
    (weightRun n d v).2 ≤ weightBudget r := by
  have hd : 2*d ≤ r := by omega
  have h := Newton.sample_bound d v hv
  have hy := Newton.weight_numerator n d v hv
  have hh : 2*d+1+(n*n+(start d+2*d))+n*n ≤ dotWidth r r r := by
    have := Nat.mul_le_mul hn hn
    unfold dotWidth
    omega
  simp only [weightRun,normalized_eq,reconstruct_eq,dot_out,weightBudget]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_
    (newton_cost h (by omega) hd hb)) (dot_cost (Newton.coefficients h) id hn hd hb))
    (scale_cost hn (by omega) (hy.trans (Nat.pow_le_pow_right (by decide) hh)))
  calc
    _ ≤ ∑ _i : Fin (2*d+1), sampleBudget r := by
      apply sum_le_sum
      intro i _
      rw [hv i]
      exact sample_cost (by unfold query; omega) (by omega)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)

end GraphCounts.Arithmetic
