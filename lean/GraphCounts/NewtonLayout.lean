import GraphCounts.EmitLinear

/-! Closed register addresses for the two triangular passes. A level k
receives k+1 entries, emits k forward differences and, on the way back,
emits 2k+1 additional instructions for k positive. -/
namespace GraphCounts.Flat.NewtonLayout
open Binary Register

def tri (k : ℕ) := k*(k+1)/2

theorem tri_succ (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
  omega

theorem tri_mono : Monotone tri := monotone_nat_of_le_succ fun k => by
  rw [tri_succ]; omega

def entry (d D k : ℕ) := d + (tri D - tri k)
def leave (d D k : ℕ) := d + tri D + k*(k+2)

theorem entry_succ (d D k : ℕ) (h : k+1 ≤ D) :
    entry d D (k+1) + (k+1) = entry d D k := by
  have a := tri_mono h
  rw [tri_succ] at a
  simp only [entry,tri_succ]
  omega

theorem leave_succ (d D k : ℕ) :
    leave d D (k+1) = leave d D k + 2*(k+1)+1 := by unfold leave; ring

def row (d D : ℕ) (v : ℕ → Ref) (k i : ℕ) : Ref :=
  if k = D then v i else .result (entry d D (k+1)+i)

def coefficient (d D : ℕ) (v : ℕ → Ref) (k : ℕ) : Ref :=
  if k = 0 then row d D v 0 0 else .result (leave d D k-1)

def front (d D : ℕ) (v : ℕ → Ref) (k : ℕ) :=
  diffBits k (entry d D k) (row d D v k)

def rear (x d D : ℕ) (v : ℕ → Ref) (k : ℕ) :=
  backBits x k (leave d D (k-1)) (row d D v k 0)
    (fun i => coefficient d D v (k-1-i))

def down (k : ℕ) (f : ℕ → Word) := pieces k (fun i => f (k-i))
def up (k : ℕ) (f : ℕ → Word) := pieces k (fun i => f (i+1))

theorem down_succ (k : ℕ) (f : ℕ → Word) :
    down (k+1) f = f (k+1) ++ down k f := by
  rw [down,pieces_first]
  simp only [Nat.sub_zero,Nat.add_sub_add_right,down]

theorem up_succ (k : ℕ) (f : ℕ → Word) :
    up (k+1) f = up k f ++ f (k+1) := pieces_last _ _

def bits (x d D : ℕ) (v : ℕ → Ref) (k : ℕ) :=
  down k (front d D v) ++ up k (rear x d D v)

theorem bits_succ (x d D : ℕ) (v : ℕ → Ref) (k : ℕ) :
    bits x d D v (k+1) =
      (front d D v (k+1) ++ bits x d D v k) ++ rear x d D v (k+1) := by
  simp only [bits,down_succ,up_succ,List.append_assoc]

end GraphCounts.Flat.NewtonLayout
