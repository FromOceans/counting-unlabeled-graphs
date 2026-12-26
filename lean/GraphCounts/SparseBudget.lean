import GraphCounts.SparseCharge

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t start M : ℕ}

def logCost (D M : ℕ) := (2*(D+1)).size + M.size + 1

theorem size_mono {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size :=
  Nat.size_le.mpr (h.trans_lt (Nat.size_le.mp le_rfl))

theorem slots_charge (S : Finset (Fin (D+1))) (a : ℕ) (large : D < start)
    (bound : start+t*(D+1) ≤ M) :
    a*slots S t start ≤ a*(t*S.card) +
      (a + (a*a+t*(runCount S+2))*logCost D M)*(D+1) := by
  have c : S.card ≤ D+1 := by simpa using S.card_le_univ
  have l := size_mono (show D ≤ 2*(D+1) by omega)
  have h := size_mono ((Nat.add_le_add_left (Nat.mul_le_mul_left t c) start).trans bound)
  have b : lossBound S t start+1 ≤ (runCount S+2)*logCost D M := by
    unfold lossBound logCost
    nlinarith only [h,Nat.mul_le_mul_left (runCount S+1) l,
      Nat.zero_le (runCount S*M.size), Nat.zero_le (runCount S),
      Nat.zero_le M.size,Nat.zero_le (2*(D+1)).size]
  have g : Real.log (2*S.card : ℝ) ≤ (logCost D M:ℝ) :=
    (log_size (M := 2*(D+1)) (by omega)).trans (by exact_mod_cast (show (2*(D+1)).size ≤ logCost D M by unfold logCost; omega))
  have u := (slots_tight S t large).trans (min_le_right _ _)
  apply (Nat.mul_le_mul_left a u).trans
  rw [mul_add,← mul_assoc a (slack _ _ _)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (slack_charge (t := t) a b g)) _

namespace Frame
variable (F : Frame) (D a M : ℕ)

def charge (h : ℕ) := F.steps D h * (a+a*a*logCost D M) +
  (F.variation D h+2*h)*logCost D M

variable {F D a M} {u v : ℕ}

theorem charge_step (a M : ℕ) (z : F.Clean D u v) (e : F.steps D u < F.steps D v) :
    F.charge D a M u + (a+(a*a+(v-u)*(runCount (F.active D u v)+2))*logCost D M)
      ≤ F.charge D a M v := by
  have x := variation_step z
  have y := Nat.mul_le_mul_right (a+a*a*logCost D M) e
  have r : F.variation D u+2*u+(v-u)*(runCount (F.active D u v)+2)
      ≤ F.variation D v+2*v := by
    rw [mul_add]
    have := z.1
    omega
  have l := Nat.mul_le_mul_right (logCost D M) r
  unfold charge
  rw [Nat.succ_mul] at y
  linarith only [l,y]

end Frame
end GraphCounts.BitLayer.Sparse
