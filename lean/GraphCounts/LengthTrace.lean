import GraphCounts.TargetFormula

/-! Evaluate fixed expressions for verifier parameters with arithmetic logs. -/
namespace GraphCounts.LengthExpr
open Arithmetic Mark.Joint

def traced : LengthExpr → ℕ → Scalar
  | .lit a, _ => Scalar.lit a
  | .input, n => Scalar.lit n
  | .plus x y, n => Scalar.bin .add (x.traced n) (y.traced n)
  | .times x y, n => Scalar.bin .mul (x.traced n) (y.traced n)

theorem traced_val (e : LengthExpr) (n : ℕ) : (e.traced n).val = e.eval n := by
  induction e <;> simp_all only [traced,eval,Scalar.lit,Scalar.bin,Event.out,Op.eval]

theorem traced_control (e : LengthExpr) : Scalar.Tiny id e.traced := by
  induction e with
  | lit a => exact fixedTiny a
  | input => exact Scalar.tiny fun _ => le_rfl
  | plus _ _ a b => exact a.add b
  | times _ _ a b => exact a.mul b

theorem traced_fee (e : LengthExpr) : FeeBound id (fun n => cost (e.traced n).log) := by
  obtain ⟨P,hP,g⟩ := e.traced_control.ctrl
  exact ⟨P,hP,fun n => (g n).2⟩

end GraphCounts.LengthExpr

namespace GraphCounts.Register.Formula
open Arithmetic Mark.Joint

theorem divide_bound : FeeBound id (fun m => (divide m).fee) := by
  obtain ⟨P,hP,g⟩ := finish_control (m := id) (r := id) (y := fun _ => 0)
    (fun _ => le_rfl) (fun _ => Nat.zero_le _)
  exact ⟨P,hP,fun m => (fee_le (fun _ => 0) (divide m)).trans (g m).2⟩

end GraphCounts.Register.Formula
