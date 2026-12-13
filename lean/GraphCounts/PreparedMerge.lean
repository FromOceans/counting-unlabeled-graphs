import GraphCounts.PreparedCost

/-! Lift preparation fees through both histogram sums. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Decode Decode.Row Finset
variable {α : Type}

def buildSum (f : α → Code ℕ Unit × ℕ) : List α → Code ℕ Unit × ℕ
  | [] => (lit 0,0)
  | i::l =>
    let x := f i
    let y := buildSum f l
    (binary .add x.1 y.1,x.2+y.2)

theorem buildSum_eq {f : α → Code ℕ Unit × ℕ} {g : α → Code ℕ Unit}
    (h : ∀ i, (f i).1 = g i) (l : List α) : (buildSum f l).1 = foldCode g l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [buildSum,foldCode,h,ih]

theorem buildSum_bound {f : α → Code ℕ Unit × ℕ} {l : List α} {r b : ℕ}
    (hl : l.length ≤ r) (h : ∀ i ∈ l, (f i).2 ≤ b) : (buildSum f l).2 ≤ r*b := by
  apply le_trans _ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => simp [buildSum]
  | cons i l ih =>
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add a (ih t)

variable {k : ℕ} (n : Fin k → ℕ) (u : Target k)

def buildCell (j : Cycles n) (i : HistogramIndex n) :=
  let r := root n j i
  let q := prepared r.marks r.n r.c r.m r.f
  (q.1.seq (digitCode (planSize n) j.val (stretchFactor (planSize n)) (sums i 2) i.1.val),q.2)

def buildRow (j : Cycles n) := buildSum (buildCell n j) (selectedList n u j)
def buildMerge := buildSum (buildRow n u) (Enumeration.fin (planSize n+1)).data

theorem buildMerge_eq : (buildMerge n u).1 = mergeCode n u := by
  apply buildSum_eq
  intro j
  apply buildSum_eq
  intro i
  simp only [buildCell,prepared_code]
  rfl

theorem buildMerge_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (n : Fin k → ℕ) (u : Target k),
      (buildMerge n u).2 ≤ P (totalSize n) := by
  obtain ⟨P,hP,g⟩ := prepared_bound (2*k+2)
  have p := planSize_poly k
  have t : NatPolynomial (inputBound k) :=
    (((NatPolynomial.const 2).mul (p.mul p)).add (.const 1)).mul p
  refine ⟨_,(p.add (.const 1)).mul (((cell_poly (2*k+2)).comp p).mul (hP.comp t)),?_⟩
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
  exact g len (root_small n j i) ok

end GraphCounts.Register.Code
