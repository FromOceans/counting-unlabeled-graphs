import GraphCounts.StackReduction

/-! A two-way infinite tape with a head at the origin of the local
coordinate system. A zipper stores the two finite nonblank regions,
allowing redundant blank symbols at either end. -/
namespace GraphCounts.Many
variable {A : Type}

inductive Move | left | stay | right
  deriving Fintype

structure Zipper (A : Type) where
  left : List A
  right : List A

def atList (blank : A) (l : List A) (n : ℕ) := l[n]?.getD blank

def view (blank : A) (z : Zipper A) : ℤ → A
  | .ofNat i => atList blank z.right i
  | .negSucc i => atList blank z.left i

def offset : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

def edit (a : A) (d : Move) (s : ℤ → A) (i : ℤ) :=
  if i + offset d = 0 then a else s (i + offset d)

def slide (blank a : A) (z : Zipper A) : Move → Zipper A
  | .left => ⟨z.left.tail,atList blank z.left 0::a::z.right.tail⟩
  | .stay => ⟨z.left,a::z.right.tail⟩
  | .right => ⟨a::z.left,z.right.tail⟩

theorem view_slide (blank a : A) (z : Zipper A) (d : Move) :
    view blank (slide blank a z d) = edit a d (view blank z) := by
  funext i
  cases d with
  | stay =>
    cases i with
    | ofNat i =>
      rw [edit,offset,add_zero]
      cases i with
      | zero => rfl
      | succ i =>
        rw [if_neg (by simp; omega)]
        simp only [slide,view,atList,List.getElem?_cons_succ,List.getElem?_tail]
    | negSucc i => simp [slide,edit,offset,view]
  | left =>
    cases i with
    | ofNat i =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [edit,offset,show Int.ofNat (i+1) + (-1) = Int.ofNat i by simp]
        cases i <;> simp [slide,view,atList,List.getElem?_tail]
        omega
    | negSucc i =>
      rw [edit,offset,show Int.negSucc i + (-1) = Int.negSucc (i+1) by omega]
      simp [slide,view,atList,List.getElem?_tail]
  | right =>
    cases i with
    | ofNat i =>
      rw [edit,offset,show Int.ofNat i + 1 = Int.ofNat (i+1) by simp]
      rw [if_neg (by simp; omega)]
      simp only [slide,view,atList,List.getElem?_tail]
    | negSucc i =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [edit,offset,show Int.negSucc (i+1) + 1 = Int.negSucc i by omega]
        simp [slide,view,atList]

end GraphCounts.Many
