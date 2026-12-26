import GraphCounts.SparseBudget

namespace GraphCounts.BitLayer.Sparse.Frame
variable (F : Frame) (d a M start : ℕ)

theorem layout_bound (large : 2*d < start) (h : ℕ) (room : start+h*(2*d+1) ≤ M) :
    a*(F.layout d start h).stop ≤
      a*(start+F.demand (2*d) h) + F.charge (2*d) a M h * (2*d+1) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero =>
      rw [layout]
      exact le_trans (Nat.mul_le_mul_left a (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    | succ h =>
      let u := F.prior (2*d) (h+1)
      let t := h+1-u
      let p := F.layout d start u
      have l : u < h+1 := F.prior_lt _ _
      have e : u+t = h+1 := Nat.add_sub_of_le l.le
      have z : F.Clean (2*d) u (u+t) := by rw [e]; exact F.prior_clean _ _
      have steps : F.steps (2*d) u < F.steps (2*d) (u+t) := by rw [e]; exact F.steps_lt _ _
      have r := charge_step a M z steps
      rw [Nat.add_sub_cancel_left] at r
      have c := Nat.mul_le_mul_right (2*d+1) r
      have valid := F.layout_valid d start u
      have b : p.stop+t*(2*d+1) ≤ M := by
        apply (Nat.add_le_add_right valid.upper _).trans
        rwa [add_assoc,← add_mul,e]
      have g := slots_charge (F.active (2*d) u (u+t)) a (large.trans_le valid.lower) b
      have j := ih u l ((Nat.add_le_add_left (Nat.mul_le_mul_right (2*d+1) l.le) _).trans room)
      have m := demand_step z
      rw [e] at m
      rw [layout,m]
      change a*(p.stop+slots (F.active (2*d) u (u+t)) t p.stop) ≤ _
      rw [e] at c
      rw [e] at g
      rw [e]
      unfold p at *
      linarith only [g,c,j]

theorem charge_bound (h : ℕ) :
    F.charge (2*d) a M h ≤ (2*(2*d+1)+1)*(a+a*a*logCost (2*d) M) +
      (F.variation (2*d) h+2*h)*logCost (2*d) M :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (F.steps_le _ _)) _

end GraphCounts.BitLayer.Sparse.Frame
