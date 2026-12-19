import GraphCounts.NewtonLayout

/-! Match the two triangular streams to the existing recursive compiler,
including degree zero, shared input rows and the final output reference. -/
namespace GraphCounts.Flat.NewtonLayout
open Register

def level (d D : ℕ) (v : ℕ → Ref) (k : ℕ) (i : Fin (k+1)) :=
  row d D v k i.val

def outputs (d D : ℕ) (v : ℕ → Ref) (k : ℕ) (i : Fin (k+1)) :=
  coefficient d D v (k-i.val)

theorem front_emit (d D k : ℕ) (v : ℕ → Ref) (h : k+1 ≤ D) :
    Emits (Code.forward (k+1)) (entry d D (k+1)) (level d D v (k+1))
      (front d D v (k+1)) (entry d D k) (level d D v k) := by
  have a := forward_emit (k+1) (entry d D (k+1)) (row d D v (k+1))
  rw [entry_succ _ _ _ h] at a
  have e : level d D v k = (fun i => Ref.result (entry d D (k+1)+i.val)) := by
    funext i
    rw [level,row,if_neg (by omega)]
  rw [e]
  exact a

theorem rear_emit (x d D k : ℕ) (v : ℕ → Ref) :
    Emits (Code.back x (k+1)) (leave d D k)
      (Sum.elim (level d D v (k+1)) (outputs d D v k))
      (rear x d D v (k+1)) (leave d D (k+1)) (outputs d D v (k+1)) := by
  have a := back_emit x (k+1) (leave d D k) (level d D v (k+1))
    (fun i => coefficient d D v (k-i))
  have e : outputs d D v (k+1) =
      Fin.cases (Ref.result (leave d D k+2*(k+1)))
        (fun i : Fin (k+1) => coefficient d D v (k-i.val)) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change coefficient d D v (k+1-0) = _
      rw [Nat.sub_zero,coefficient,if_neg (by omega),leave_succ,Nat.add_sub_cancel]
      rfl
    | succ i =>
      change coefficient d D v (k+1-(i.val+1)) = coefficient d D v (k-i.val)
      rw [Nat.add_sub_add_right]
  rw [e,leave_succ]
  exact a

theorem emit_level (x d D : ℕ) (v : ℕ → Ref) (k : ℕ) (h : k ≤ D) :
    Emits (Code.newton x k) (entry d D k) (level d D v k)
      (bits x d D v k) (leave d D k) (outputs d D v k) := by
  induction k with
  | zero =>
    have a := Emits.ret (Src.slot : Fin 1 → Src (Fin 1)) (entry d D 0) (level d D v 0)
    have e : outputs d D v 0 = mapSrc (level d D v 0) Src.slot := by
      funext i
      have u : i = 0 := by apply Fin.ext; simp
      subst i
      rfl
    have u : entry d D 0 = leave d D 0 := by simp [entry,leave,tri]
    simp only [bits,down,up,pieces_zero,List.append_nil,e,← u,Code.newton]
    exact a
  | succ k ih =>
    rw [Code.newton,bits_succ]
    exact ((front_emit d D k v h).seq (ih (by omega))).keep.seq (rear_emit x d D k v)

theorem newton_emit (x d D : ℕ) (v : ℕ → Ref) :
    Emits (Code.newton x D) d (fun i => v i.val)
      (bits x d D v D) (leave d D D) (outputs d D v D) := by
  have a := emit_level x d D v D le_rfl
  have e : level d D v D = (fun i => v i.val) := by funext i; simp [level,row]
  rw [e,show entry d D D = d by simp [entry]] at a
  exact a

end GraphCounts.Flat.NewtonLayout
