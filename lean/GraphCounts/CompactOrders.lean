import GraphCounts.CompactBlock

/-! Address the consecutive part first, followed by at most twice
the binary length in residue-class rows. Each ticket has a distinct
physical address. -/
namespace GraphCounts.BitLayer.Compact.Block
open Taper Triangle
variable (R : Block) {i j h k : ℕ}

def central (i h : ℕ) := R.u+pad R.d ≤ R.skew i h ∧ R.skew i h < R.v
instance (i h : ℕ) : Decidable (R.central i h) := by unfold central; infer_instance

def edge (i h : ℕ) :=
  if R.v < R.u+pad R.d then h-R.u
  else if R.skew i h < R.u+pad R.d then R.skew i h-R.u
  else pad R.d+(h+pad R.d-R.v)

theorem route (i h : ℕ) : R.order i h =
    if R.central i h then R.origin (R.skew i h)+(i-R.t)
    else lane R.d i (R.pg+R.edge i h) := by
  unfold order central edge
  split_ifs <;> first | rfl | omega | rw [add_assoc R.pg]

theorem edge_lt (b : R.covers i h) : R.edge i h < 2*pad R.d := by
  have p : 0 < pad R.d := by
    have z := R.fit
    have r := R.pos
    have t : 1 < (2*R.d).size := by
      by_contra! e
      have := (Nat.lt_size_self (2*R.d)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) e)
      omega
    unfold pad
    omega
  unfold covers at b
  unfold edge
  split_ifs <;> omega

theorem edge_inj (a : R.covers i h) (b : R.covers i k)
    (u : ¬R.central i h) (v : ¬R.central i k)
    (e : R.edge i h = R.edge i k) : h = k := by
  have g := R.adj_le a.1 (a.2.1.trans_le R.fit)
  unfold covers at a b
  unfold central skew at u v
  unfold edge skew at e
  split_ifs at e <;> omega

theorem bulk_bounds (a : R.covers i h) (b : R.central i h) :
    R.start ≤ R.order i h ∧ R.order i h < R.start+R.bulk := by
  have e := Nat.mul_le_mul_right R.w
    (show R.skew i h-(R.u+pad R.d)+1 ≤ R.v-(R.u+pad R.d) by unfold central at b; omega)
  rw [Nat.succ_mul] at e
  rw [route,if_pos b,origin,bulk]
  unfold covers at a
  omega

theorem edge_bounds (a : R.covers i h) (b : ¬R.central i h) :
    R.start+R.bulk ≤ R.order i h ∧ R.order i h < R.stop := by
  have u := R.edge_lt a
  have v := col_lt (a.2.1.trans_le R.fit)
  have p : 0 < stride R.d := Nat.two_pow_pos _
  have l := Nat.mod_lt (R.start+R.bulk) p
  have m := Nat.mod_add_div (R.start+R.bulk) (stride R.d)
  rw [mul_comm (stride R.d)] at m
  have g := Nat.mul_le_mul_right (stride R.d) u.le
  have z : R.bulk ≤ R.count := by
    rw [bulk,count,mul_comm R.w]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [route,if_neg b,lane,pg,add_mul,add_mul,one_mul,stop,add_mul]
  omega

theorem bounds (a : R.covers i h) : R.start ≤ R.order i h ∧ R.order i h < R.stop := by
  by_cases b : R.central i h
  · have z : R.bulk ≤ R.count := by
      rw [bulk,count,mul_comm R.w]
      exact Nat.mul_le_mul_right _ (by omega)
    have := R.bulk_bounds a b
    unfold stop
    omega
  · have := R.edge_bounds a b
    omega

private theorem pair {x y a b m : ℕ} (h : a < m) (g : b < m)
    (e : x*m+a = y*m+b) : x = y ∧ a = b := by
  have v : 0 < m := by omega
  rw [add_comm _ a,add_comm _ b] at e
  have t := congrArg (· / m) e
  simp only [Nat.add_mul_div_right _ _ v,Nat.div_eq_of_lt h,Nat.div_eq_of_lt g,zero_add] at t
  subst y
  rw [add_comm a,add_comm b] at e
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem distinct (a : R.covers i h) (b : R.covers j k) (e : R.order i h = R.order j k) :
    i = j ∧ h = k := by
  by_cases u : R.central i h
  · have v : R.central j k := by
      by_contra z
      have := R.edge_bounds b z
      have := R.bulk_bounds a u
      omega
    rw [route,route,if_pos u,if_pos v,origin,origin,add_assoc,add_assoc] at e
    have w := R.pos
    have r := pair (by have := a.2.1; omega : i-R.t < R.w)
      (by have := b.2.1; omega : j-R.t < R.w) (Nat.add_left_cancel e)
    have p := a.1
    have q := b.1
    obtain rfl : i = j := by omega
    have g := R.adj_le p (a.2.1.trans_le R.fit)
    unfold central skew at u v
    unfold skew at r
    exact ⟨rfl,by omega⟩
  · have v : ¬R.central j k := by
      intro z
      have := R.edge_bounds a u
      have := R.bulk_bounds b z
      omega
    rw [route,route,if_neg u,if_neg v,lane,lane,add_comm (col _ i),add_comm (col _ j)] at e
    obtain ⟨z,r⟩ := pair (col_lt (a.2.1.trans_le R.fit)) (col_lt (b.2.1.trans_le R.fit)) e
    obtain rfl : i = j := Nat.add_left_cancel r
    exact ⟨rfl,R.edge_inj a b u v (Nat.add_left_cancel z)⟩

end GraphCounts.BitLayer.Compact.Block
