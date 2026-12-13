import GraphCounts.ListDecoder

/-! List construction charges for the cached dependent product.
A layer pays for traversal of its alphabet, mapping over all tails
and concatenating the blocks. These charges exclude data arithmetic. -/
namespace GraphCounts.Enumeration
variable {α : Type} [DecidableEq α] {F : α → Type}
  (f : ∀ i, List (F i))

theorem table_cons (i : α) (l : List α) :
    (tables f (i::l)).length = (f i).length * (tables f l).length := by
  rw [tables]
  generalize f i = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    rw [Nat.succ_mul,add_comm]

def tableWork : List α → ℕ
  | [] => 1
  | i::l => tableWork l + 1 + (f i).length + 2*(tables f (i::l)).length

theorem table_positive (h : ∀ i, 0 < (f i).length) (l : List α) :
    0 < (tables f l).length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih => rw [table_cons]; exact Nat.mul_pos (h i) ih

theorem table_le (h : ∀ i, 0 < (f i).length) (l : List α) :
    tableWork f l ≤ (l.length+1)*(1+3*(tables f l).length) := by
  induction l with
  | nil => simp [tableWork,tables]
  | cons i l ih =>
    have a := Nat.le_mul_of_pos_left (tables f l).length (h i)
    have b := Nat.le_mul_of_pos_right (f i).length (table_positive f h l)
    rw [tableWork,table_cons,List.length_cons,Nat.succ_mul (l.length+1)]
    have u := ih.trans (Nat.mul_le_mul_left (l.length+1)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 a) 1))
    omega

def piWork (a : Enumeration α) (g : ∀ i, Enumeration (F i)) :=
  tableWork (fun i => (g i).data) a.data + (a.pi g).data.length

theorem pi_le (a : Enumeration α) (g : ∀ i, Enumeration (F i))
    (h : ∀ i, 0 < (g i).data.length) :
    piWork a g ≤ (a.data.length+1)*(1+3*(a.pi g).data.length) + (a.pi g).data.length := by
  apply Nat.add_le_add _ le_rfl
  simp only [pi,List.length_map]
  exact table_le _ h _

end GraphCounts.Enumeration
