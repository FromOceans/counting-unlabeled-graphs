import GraphCounts.OrderCache

/-! Exact and modular counting share the same traversal. Reduce the
Burnside numerator modulo n! times the requested modulus. -/
namespace GraphCounts.BitLayer.OnePass
open Finset Decode BulkDP

def visit (m : ℕ) : List ℕ → ℕ → List ℕ → Job
  | [],s,_ => fun M => ((if s = 0 then 1 else 0)%m,M)
  | i::I,s,G => remember (i::I,s,G) (sumJobs m (fun r M =>
      let t := s-i*r
      let v := visit m I t (trim t I (jump i r I G.tail)) M
      let c := factor s i r * 2^(U i r + r*G.headD 0)
      (c*v.1%m,v.2)) (s/i+1))

theorem visit_ok (m : ℕ) (I : List ℕ) (s : ℕ) (G : List ℕ) :
    OnePass.Gives m (visit m I s G) (OnePass.solve I s G) := by
  induction I generalizing s G with
  | nil =>
    intro M e
    rw [visit,OnePass.solve]
    exact ⟨rfl,e⟩
  | cons i I ih =>
    rw [visit]
    apply remember_ok (i::I,s,G)
    change OnePass.Gives _ _ (OnePass.solve (i::I) s G)
    rw [OnePass.solve]
    apply sumJobs_ok
    intro r M e
    have h := ih (s-i*r) (trim (s-i*r) I (jump i r I G.tail)) M e
    refine ⟨?_,h.2⟩
    dsimp only
    rw [h.1,Nat.mul_mod_mod]

def evaluate (n m : ℕ) :=
  let I := OnePass.order n
  visit m I n (I.map (fun _ => 0)) ∅

theorem evaluate_ok (n m : ℕ) : (evaluate n m).1 = n.factorial * a n % m := by
  rw [evaluate,((visit_ok _ _ _ _) _ (OnePass.fresh m)).1,solve_all]

def countMod (n m : ℕ) := (evaluate n (n.factorial*m)).1 / n.factorial
def count (n : ℕ) := countMod n 0

theorem countMod_ok (n m : ℕ) : countMod n m = a n % m := by
  rw [countMod,evaluate_ok,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem count_ok (n : ℕ) : count n = a n := by rw [count,countMod_ok,Nat.mod_zero]

end GraphCounts.BitLayer.OnePass
