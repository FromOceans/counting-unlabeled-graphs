import GraphCounts.EmitRows

/-! Each term of a linear form emits a multiplication and an addition.
In a back substitution the final subtraction follows these pairs. -/
namespace GraphCounts.Flat
open Binary Register Arithmetic
variable {ι : Type}

def accumulator (d i : ℕ) : Ref :=
  if i = 0 then .imm 0 else .result (d+2*i-1)

def termBits (x : ℕ) (idx : ℕ → ℕ) (d : ℕ) (v : ℕ → Ref) (i : ℕ) :=
  instruction (d+2*i) .mul (.imm (fastChoose x (idx i))) (v i) ++
  instruction (d+2*i+1) .add (accumulator d i) (.result (d+2*i))

theorem linear_emit {k : ℕ} (x : ℕ) (idx : ℕ → ℕ) (row : Fin k → ι)
    (d : ℕ) (u : ι → Ref) (v : ℕ → Ref) (e : ∀ i, u (row i) = v i.val) (m : ℕ) (h : m ≤ k) :
    Emits (Code.linear x idx row m) d u (pieces m (termBits x idx d v))
      (d+2*m) (fun _ => accumulator d m) := by
  induction m with
  | zero =>
    rw [pieces_zero]
    exact Emits.lit 0 d u
  | succ i ih =>
    let j : Fin k := ⟨i,h⟩
    have a := ih (by omega)
    have b := (Emits.lit (fastChoose x (idx i)) (d+2*i) u).bin
      (Emits.get (row j) (d+2*i) u) .mul
    have c := a.bin b .add
    simp only [e,List.nil_append,List.append_assoc] at c
    have t : accumulator d (i+1) = .result (d+2*i+1) := by
      rw [accumulator,if_neg (by omega)]
      congr 1
    rw [Code.linear,dif_pos (show i < k from h),pieces_last,t,
      show d+2*(i+1) = d+2*i+1+1 by omega]
    exact c

def backBits (x k d : ℕ) (a : Ref) (v : ℕ → Ref) :=
  pieces k (termBits x Nat.succ d v) ++ instruction (d+2*k) .sub a (accumulator d k)

theorem back_emit (x k d : ℕ) (u : Fin (k+1) → Ref) (v : ℕ → Ref) :
    Emits (Code.back x k) d (Sum.elim u (fun i => v i.val))
      (backBits x k d (u 0) v) (d+2*k+1)
      (Fin.cases (.result (d+2*k)) (fun i => v i.val)) := by
  let w : Fin (k+1) ⊕ Fin k → Ref := Sum.elim u (fun i => v i.val)
  have a := (Emits.get (.inl 0) d w).bin
    (linear_emit x Nat.succ Sum.inr d w v (fun _ => rfl) k le_rfl) .sub
  simp only [List.nil_append] at a
  have b := a.keep.post
    (Fin.cases (.slot (.inr ())) (fun i : Fin k => .slot (.inl (.inr i))))
  convert b using 1
  funext i
  cases i using Fin.cases <;> rfl

end GraphCounts.Flat
