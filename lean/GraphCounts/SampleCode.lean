import GraphCounts.NewtonCode

/-! Compile graph-sample normalization and weight rescaling. Constants are
part of the straight-line description. Their computation is a separate task. -/
namespace GraphCounts.Register.Code
open Arithmetic
variable {ι : Type}

def sampleCode (n d : ℕ) (i : ι) : Code ι Unit :=
  if d = 0 then get i else
    binary .mod (binary .div (binary .mul (lit n.factorial) (get i))
      (lit (2^cut n d))) (lit (2^n))

theorem sample_model (n d : ℕ) (i : ι) (v : ι → ℕ) :
    (sampleCode n d i).Models v
      ⟨(sampleTrace n d (v i)).1,(sampleTrace n d (v i)).2⟩ := by
  constructor
  · rw [sample_out,sampleCode]
    split <;> simp only [get_out,binary_out,lit_out,Op.eval]
  · unfold sampleCode sampleTrace
    split
    · exact le_rfl
    · simp only [binary_cost,binary_out,lit_cost,get_cost,lit_out,get_out,Op.eval,
        Event.out,choose_out,fastChoose_eq,factorial_out,power_out,cut,cost,
        List.map_cons,List.sum_cons]
      omega

def sampleRow (d : ℕ) :=
  tab (2*d+1) (fun i => sampleCode (query d i) d i)

theorem sample_row_val (d : ℕ) (v : Fin (2*d+1) → ℕ) (i : Fin (2*d+1)) :
    ((sampleRow d).run v).1 i = Arithmetic.normalized d v i.val := by
  rw [sampleRow,tab_val,Arithmetic.normalized,cacheRow_eq _ i.isLt,dif_pos i.isLt]
  exact (sample_model _ _ _ _).val

theorem sample_row_cost (d : ℕ) (v : Fin (2*d+1) → ℕ) :
    (sampleRow d).costAt v ≤ ∑ i, cost (sampleTrace (query d i) d (v i)).2 := by
  rw [sampleRow,tab_cost]
  exact Finset.sum_le_sum fun i _ => (sample_model _ _ _ _).work

def scaleCode (n d : ℕ) : Code Unit Unit :=
  binary .div (binary .mul (get ()) (lit (2^(n.choose 2)))) (lit (2^(n*d)))

theorem scale_model (n d : ℕ) (v : Unit → ℕ) :
    (scaleCode n d).Models v ⟨(rescale n d (v ())).1,(rescale n d (v ())).2⟩ := by
  constructor
  · simp only [scaleCode,rescale_out,binary_out,get_out,lit_out,Op.eval]
  · simp only [scaleCode,binary_cost,binary_out,lit_cost,get_cost,lit_out,get_out,Op.eval,
      rescale,Event.out,choose_out,fastChoose_eq,power_out,cost,List.map_cons,List.sum_cons]
    omega

end GraphCounts.Register.Code
