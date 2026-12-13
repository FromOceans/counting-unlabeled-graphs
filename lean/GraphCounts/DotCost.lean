import GraphCounts.ChooseCost

/-! A common trace for Newton evaluation and back substitution. -/
namespace GraphCounts.Arithmetic
open Finset Mark.Joint
variable {x D B r : ℕ} {f : ℕ → ℕ}

def dot (x : ℕ) (idx f : ℕ → ℕ) : ℕ → ℕ × List Event
  | 0 => (0,[])
  | i+1 =>
    let a := dot x idx f i
    let c := chooseTrace x (idx i)
    let p : Event := ⟨.mul,c.1,f i⟩
    let s : Event := ⟨.add,a.1,p.out⟩
    (s.out,s::p::(c.2 ++ a.2))

theorem dot_out (x : ℕ) (idx f : ℕ → ℕ) (m : ℕ) :
    (dot x idx f m).1 = ∑ i ∈ range m, fastChoose x (idx i)*f i := by
  induction m with
  | zero => simp [dot]
  | succ m ih => simp only [dot,Event.out,Op.eval,choose_out,ih,sum_range_succ]

theorem dot_length (x : ℕ) (idx f : ℕ → ℕ) (m : ℕ) :
    (dot x idx f m).2.length ≤ m*(2*x+5) := by
  induction m with
  | zero => simp [dot]
  | succ m ih =>
    simp only [dot,List.length_cons,List.length_append]
    rw [Nat.succ_mul m]
    have := choose_length x (idx m)
    omega

def dotWidth (x D B : ℕ) := x*x+x*x+(D+1)+B

theorem dot_fits (h : Newton.bounded D B f) (idx : ℕ → ℕ) {m : ℕ} (hm : m ≤ D+1) :
    Fits (dotWidth x D B) (dot x idx f m).2 := by
  induction m with
  | zero => simp [dot,Fits]
  | succ m ih =>
    have sm : m ≤ D := by omega
    have prev := ih (by omega)
    have a : (dot x idx f m).1 ≤ 2^(dotWidth x D B) := by
      rw [dot_out]
      exact (Newton.sum_bound h idx _ (range_mono (by omega))).trans
        (Nat.pow_le_pow_right (by decide) (by unfold dotWidth; omega))
    have b : (chooseTrace x (idx m)).1 ≤ 2^(x*x) := by
      rw [choose_out]
      exact Newton.choose _ _
    have prod := Mark.mul_bits b (h m sm)
    have coeff := (choose_fits (le_refl x) (idx m)).mono
      (show x*x+x*x ≤ dotWidth x D B by unfold dotWidth; omega)
    have rest := (fits_append _ _ _).mpr ⟨coeff,prev⟩
    rw [dot]
    simp only [Fits,List.forall_mem_cons,Event.out,Op.eval]
    refine ⟨⟨a,prod.trans ?_⟩,⟨b.trans ?_,(h m sm).trans ?_⟩,rest⟩ <;>
      apply Nat.pow_le_pow_right (by decide : 0 < 2) <;> unfold dotWidth <;> omega

def dotBudget (r : ℕ) := (r+1)*(2*r+5)*charge (dotWidth r r r)

theorem dotWidth_poly : NatPolynomial (fun x => dotWidth x x x) := by
  have v := NatPolynomial.var
  exact (((v.mul v).add (v.mul v)).add (v.add (.const 1))).add v

theorem dotBudget_poly : NatPolynomial dotBudget := by
  have v := NatPolynomial.var
  exact ((v.add (.const 1)).mul (((NatPolynomial.const 2).mul v).add (.const 5))).mul
    (charge_poly.comp dotWidth_poly)

theorem dot_width_le (hx : x ≤ r) (hd : D ≤ r) (hb : B ≤ r) :
    dotWidth x D B ≤ dotWidth r r r := by
  unfold dotWidth
  gcongr

theorem dot_cost (h : Newton.bounded D B f) (idx : ℕ → ℕ)
    (hx : x ≤ r) (hd : D ≤ r) (hb : B ≤ r) :
    cost (dot x idx f (D+1)).2 ≤ dotBudget r := by
  have fit := (dot_fits (x := x) h idx le_rfl).mono (dot_width_le hx hd hb)
  apply (cost_le fit).trans
  apply Nat.mul_le_mul_right
  exact (dot_length _ _ _ _).trans (Nat.mul_le_mul (by omega) (by omega))

end GraphCounts.Arithmetic
