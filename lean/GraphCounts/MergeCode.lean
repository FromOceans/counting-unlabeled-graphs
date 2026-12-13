import GraphCounts.SumCode

/-! Compile all selected histogram cells without constructing a query set
or testing the value of a graph answer. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Decode

def digitCode (n c t f i : ℕ) : Code Unit Unit :=
  let u := binary .mul (get ()) (lit (n.factorial*t^c))
  let a := (t*n).factorial * 2^((t/2)*(2*c-f))
  binary .mod (binary .div (binary .div u (lit a)) (lit ((2^t)^i))) (lit (2^t))

theorem digit_model (n c t f i : ℕ) (v : Unit → ℕ) :
    (digitCode n c t f i).Models v (digitRun n c t f i (v ())) := by
  unfold digitCode digitRun
  apply Models.bin
  · apply Models.bin
    · apply Models.bin
      · apply Models.bin
        · exact model_input _ _
        · exact ⟨rfl,Nat.zero_le _⟩
      · exact ⟨rfl,Nat.zero_le _⟩
    · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩

variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k)

def cellCode (j : Cycles n) (i : HistogramIndex n) : Code ℕ Unit :=
  let t := stretchFactor (planSize n)
  let p := jointCode (dilate t (marks n)) (t*planSize n) j.val
    (multAt t (multiplicities i)) (sumAt t (sums i))
  p.seq (digitCode (planSize n) j.val t (sums i 2) i.1.val)

theorem cell_spec (h : Accurate o n) (j : Cycles n) (i : HistogramIndex n)
    (hi : i ∈ (full (marks n) (planSize n) j.val).cells) :
    (cellCode n j i).Within o (atCell o n j i) (fun x => x) := by
  let r := root n j i
  let p := jointCode r.marks r.n r.c r.m r.f
  have a := joint_spec o r.marks r.n r.c r.m r.f (valid_cell o n h j i hi)
  have b := digit_model (planSize n) j.val (stretchFactor (planSize n))
    (sums i 2) i.1.val (p.run o).1
  rw [show (p.run o).1 () = _ from a.val] at b
  constructor
  · rw [cellCode,seq_out]; exact b.val
  · rw [cellCode,seq_cost]; exact Nat.add_le_add a.work b.work

def selectedList (j : Cycles n) :=
  (Enumeration.cells (marks n) (planSize n)).data.filter (Enumeration.keep n u j)

theorem selected_set (j : Cycles n) : (selectedList n u j).toFinset = chosen n u j := by
  ext i
  simp only [selectedList,List.mem_toFinset,List.mem_filter,Enumeration.complete,
    Enumeration.keep_iff,true_and]

def rowCode (j : Cycles n) := foldCode (cellCode n j) (selectedList n u j)

theorem row_spec (h : Accurate o n) (j : Cycles n) :
    (rowCode n u j).Within o (mergeRow o n u j) (sumCap (fun x => x)) := by
  apply fold_spec _ (selected_set n u j) _ _ _ NatPolynomial.var
  · intro i hi
    exact cell_spec o n h j i (Finset.mem_filter.mp hi).1
  · exact (Enumeration.cells _ _).unique.filter _

def mergeCode := foldCode (rowCode n u) (Enumeration.fin (planSize n+1)).data

def mergeCap := sumCap (sumCap (fun x => x))

theorem merge_poly : NatPolynomial mergeCap := sumCap_poly (sumCap_poly .var)

theorem merge_spec (h : Accurate o n) :
    (mergeCode n u).Within o (mergeRun o n u) mergeCap :=
  all_spec (Enumeration.fin _) _ _ _ (sumCap_poly .var) (row_spec o n u h)

end GraphCounts.Register.Code
