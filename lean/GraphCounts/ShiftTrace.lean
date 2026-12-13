import GraphCounts.CorrectionProfile

/-! Euclid's algorithm and the update of one mark target. The fuel is
the first argument, which is numerically bounded on every reachable call. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Scalar

def euclid : ℕ → ℕ → ℕ → Scalar
  | 0, _, b => lit b
  | _+1, 0, b => lit b
  | k+1, a+1, b =>
    let e : Event := ⟨.mod,b,a+1⟩
    let z := euclid k e.out (a+1)
    ⟨z.val,e::z.log⟩

theorem euclid_spec {k a b r : ℕ} (h : a ≤ k) (u : a ≤ r) (v : b ≤ r) :
    (euclid k a b).val = Nat.gcd a b ∧
    (euclid k a b).log.length ≤ a ∧ Fits r (euclid k a b).log := by
  induction k generalizing a b with
  | zero =>
    have : a = 0 := by omega
    simp [this,euclid,lit,Fits]
  | succ k ih =>
    cases a with
    | zero => simp [euclid,lit,Fits]
    | succ a =>
      have t : b%(a+1) < a+1 := Nat.mod_lt b (Nat.succ_pos a)
      obtain ⟨e,l,g⟩ := ih (a := b%(a+1)) (by omega) (by omega) u
      simp only [euclid,Event.out,Op.eval,List.length_cons]
      refine ⟨e.trans (Nat.gcd_rec _ _).symm,Nat.succ_le_succ (l.trans (Nat.le_of_lt_succ t)),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact ⟨v.trans Nat.lt_two_pow_self.le,u.trans Nat.lt_two_pow_self.le⟩
      · exact g x m

def updateMark (d c C e x : ℕ) :=
  bin .add (lit x) (bin .mul (bin .sub (lit C) (lit c)) (euclid e e d))

theorem updateMark_val (d c C e : ℕ) (f : ℕ → ℕ) :
    (updateMark d c C e (f e)).val = shift d c C f e := by
  have g := (euclid_spec (a := e) (k := e) (b := d) le_rfl
    (Nat.le_add_right e d) (Nat.le_add_left d e)).1
  simp only [updateMark,bin,lit,Event.out,Op.eval,g,Mark.Joint.shift]

def updateCap (r : ℕ) := (r+3)*charge (r*r+r)

theorem updateCap_poly : NatPolynomial updateCap :=
  (NatPolynomial.var.add (.const 3)).mul
    (charge_poly.comp ((NatPolynomial.var.mul .var).add .var))

theorem updateMark_bound {d c C e x r : ℕ} (hd : d ≤ r) (hc : c ≤ r)
    (hC : C ≤ r) (he : e ≤ r) (hx : x ≤ r*r) :
    cost (updateMark d c C e x).log ≤ updateCap r := by
  obtain ⟨eq,l,g⟩ := euclid_spec le_rfl he hd
  have b : (euclid e e d).val ≤ r := by
    rw [eq]
    by_cases h : e = 0
    · simpa [h] using hd
    exact (Nat.gcd_le_left d (by omega)).trans he
  have p := Nat.mul_le_mul ((Nat.sub_le C c).trans hC) b
  have z := (Nat.lt_two_pow_self (n := r*r+r)).le
  apply le_trans (cost_le (b := r*r+r) ?_)
  · exact Nat.mul_le_mul_right _ (by simp [updateMark,bin,lit]; omega)
  · intro y hy
    simp only [updateMark,bin,lit,List.nil_append,List.append_nil,List.cons_append,List.mem_cons,
      Event.out,Op.eval] at hy
    rcases hy with rfl|rfl|rfl|t
    · constructor <;> apply le_trans _ z <;> dsimp <;> omega
    · constructor <;> apply le_trans _ z <;> dsimp <;> omega
    · constructor <;> apply le_trans _ z <;> dsimp <;> omega
    · exact g.mono (Nat.le_add_left _ _) y t

end GraphCounts.Arithmetic
