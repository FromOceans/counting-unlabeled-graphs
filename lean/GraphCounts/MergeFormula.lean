import GraphCounts.JointFormula

/-! Charge all arithmetic constants inside each selected histogram cell. -/
namespace GraphCounts.Register.Formula
open Arithmetic Mark.Joint Decode Decode.Row Finset
open Code (buildSum buildSum_eq buildSum_bound selectedList selected_set mergeCode)

variable {k : ℕ} (n : Fin k → ℕ) (u : Target k)

def buildCell (j : Cycles n) (i : HistogramIndex n) :=
  let r := root n j i
  let q := build r.marks r.n r.c r.m r.f
  let z := digit (planSize n) j.val (stretchFactor (planSize n)) (sums i 2) i.1.val
  (q.1.seq z.emit,q.2+z.fee)

def buildRow (j : Cycles n) := buildSum (buildCell n j) (selectedList n u j)
def buildMerge := buildSum (buildRow n u) (Enumeration.fin (planSize n+1)).data

theorem buildMerge_eq : (buildMerge n u).1 = mergeCode n u := by
  apply buildSum_eq
  intro j
  apply buildSum_eq
  intro i
  simp only [buildCell,build_code,digit_code]
  rfl

theorem buildMerge_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (n : Fin k → ℕ) (u : Target k),
      (buildMerge n u).2 ≤ P (totalSize n) := by
  obtain ⟨Q,hQ,w⟩ := cell_budget k
  obtain ⟨P,hP,g⟩ := Code.prepared_bound (2*k+2)
  have p := planSize_poly k
  have t : NatPolynomial (inputBound k) :=
    (((NatPolynomial.const 2).mul (p.mul p)).add (.const 1)).mul p
  refine ⟨_,(p.add (.const 1)).mul (((cell_poly (2*k+2)).comp p).mul ((hP.comp t).add hQ)),?_⟩
  intro n u
  let r := poolSize k (totalSize n)
  have hn : planSize n ≤ r := (planSize_le n).trans (Nat.le_add_right _ _)
  have hc : Fintype.card (HistogramIndex n) ≤ cellBound (2*k+2) r :=
    index_card hn (planMarks_length _ _) (fun x hx =>
      (planMarks_le n x hx).trans (Nat.le_add_left _ _))
  apply buildSum_bound
  · rw [Enumeration.length,Fintype.card_fin]
    exact Nat.add_le_add_right hn 1
  intro j _
  apply buildSum_bound
  · apply le_trans (List.length_filter_le _ _)
    rw [Enumeration.length]
    exact hc
  intro i hi
  have mem := List.mem_toFinset.mpr hi
  rw [selected_set] at mem
  have ok := valid_cell a n (fun _ _ => rfl) j i (mem_filter.mp mem).1
  have len : (root n j i).marks.length ≤ 2*k+2 := by
    simp only [root,dilate,List.length_map]
    exact planMarks_length _ _
  have b := g len (root_small n j i) ok
  have v := w a n (fun _ _ => rfl) j i (mem_filter.mp mem).1
  let r₀ := root n j i
  have x := build_fee a r₀.marks r₀.n r₀.c r₀.m r₀.f r₀.f ok (fun _ _ => rfl)
  let y := jointRun a r₀.marks r₀.n r₀.c r₀.m r₀.f
  let z := digit (planSize n) j.val (stretchFactor (planSize n)) (sums i 2) i.1.val
  have h := fee_le (fun _ => y.1) z
  apply le_trans (Nat.add_le_add x h)
  rw [add_assoc]
  exact Nat.add_le_add b v

end GraphCounts.Register.Formula
