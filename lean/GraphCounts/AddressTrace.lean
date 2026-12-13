import GraphCounts.PlanTrace

/-! Address arithmetic at the leaves and the two interpolation offsets. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Scalar Finset

def address (d j : ℕ) : Scalar :=
  let t := bin .add (lit d) (lit 1)
  let u := bin .mul (lit 64) (bin .mul t t)
  bin .add (if d = 0 then lit 0 else u) (lit j)

theorem address_val (d : ℕ) (j : Fin (2*d+1)) :
    (address d j).val = query d j := by
  by_cases h : d = 0 <;> simp [address,bin,lit,Event.out,Op.eval,query,start,h,pow_two]

def leafFees (n c : ℕ) :=
  let d := n-c
  cost [⟨.sub,n,c⟩,⟨.mul,2,d⟩,⟨.add,2*d,1⟩] +
    ∑ j : Fin (2*d+1), cost (address d j).log

def addressSize (r : ℕ) := 64*(r+1)*(r+1)+2*r+64
def leafCap (r : ℕ) := (3+(2*r+1)*6)*charge (addressSize r)

theorem leafCap_poly : NatPolynomial leafCap := by
  have a := NatPolynomial.var.add (.const 1)
  have b := (NatPolynomial.const 2).mul .var
  have h : NatPolynomial addressSize :=
    ((((NatPolynomial.const 64).mul a).mul a).add b).add (.const 64)
  exact ((NatPolynomial.const 3).add ((b.add (.const 1)).mul (.const 6))).mul
    (charge_poly.comp h)

theorem address_cost {r d : ℕ} (hd : d ≤ r) (j : Fin (2*d+1)) :
    cost (address d j).log ≤ 6*charge (addressSize r) := by
  have hj : j.val ≤ 2*d := Nat.le_of_lt_succ j.isLt
  have h := Nat.mul_le_mul (Nat.add_le_add_right hd 1) (Nat.add_le_add_right hd 1)
  have z := (Nat.lt_two_pow_self (n := addressSize r)).le
  apply le_trans (cost_le (b := addressSize r) ?_)
  · apply Nat.mul_le_mul_right
    by_cases h0 : d = 0 <;> simp [address,h0,bin,lit]
  · intro y hy
    have w : 64*((d+1)*(d+1)) ≤ addressSize r := by
      unfold addressSize
      rw [mul_assoc]
      omega
    have v : 64 ≤ addressSize r := Nat.le_add_left _ _
    have t : 2*r ≤ addressSize r := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have u : (d+1)*(d+1) ≤ addressSize r := by omega
    by_cases h0 : d = 0
    · simp [address,h0,bin,lit] at hy
      subst y
      constructor <;> apply le_trans _ z <;> dsimp <;> omega
    · simp [address,h0,bin,lit,Event.out,Op.eval] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl <;>
        constructor <;> apply le_trans _ z <;> dsimp <;> omega

theorem leafFees_bound {n c r : ℕ} (hn : n ≤ r) (hc : c ≤ r) :
    leafFees n c ≤ leafCap r := by
  have hd := (Nat.sub_le n c).trans hn
  have h := sum_le_sum (s := univ) (fun j _ => address_cost hd j)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  unfold leafCap
  rw [add_mul,mul_assoc]
  apply Nat.add_le_add _ (h.trans (Nat.mul_le_mul_right _ (by omega)))
  apply cost_le
  intro e he
  have z := (Nat.lt_two_pow_self (n := addressSize r)).le
  have v : 64 ≤ addressSize r := Nat.le_add_left _ _
  have t : 2*r ≤ addressSize r := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  simp at he
  rcases he with rfl|rfl|rfl <;> constructor <;> apply le_trans _ z <;> dsimp <;> omega

def nodeTrace (c d B x y : ℕ) : List Event :=
  [⟨.add,B,1⟩,⟨.sub,c,x⟩,⟨.mul,d,c⟩,⟨.sub,d*c,y⟩]

theorem node_bound {c d B x y r : ℕ} (hc : c ≤ r) (hd : d ≤ r) (hb : B ≤ r)
    (hx : x ≤ c) (hy : y ≤ d*c) :
    cost (nodeTrace c d B x y) ≤ 4*charge (r*r+r+1) := by
  apply cost_le
  intro e he
  have z := (Nat.lt_two_pow_self (n := r*r+r+1)).le
  have h := Nat.mul_le_mul hd hc
  simp [nodeTrace] at he
  rcases he with rfl|rfl|rfl|rfl <;> constructor <;> apply le_trans _ z <;> dsimp <;> omega

end GraphCounts.Arithmetic
