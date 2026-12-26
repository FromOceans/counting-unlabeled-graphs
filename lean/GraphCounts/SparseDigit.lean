import GraphCounts.SparseHalving

/-! Reading one digit of an affine evaluation, with arbitrary known offset. -/
namespace GraphCounts.BitLayer.Sparse

abbrev RingAt (t : ℕ) := ZMod (2^t)

def half (j : ℕ) : RingAt (j+1) := ↑(2^j : ℕ)

theorem half_val (j : ℕ) : (half j).val = 2^j := by
  rw [half,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact pow_lt_pow_right₀ (by decide) (by omega)

theorem half_twice (j : ℕ) : half j + half j = 0 := by
  rw [half,← Nat.cast_add,← mul_two,← pow_succ,ZMod.natCast_eq_zero_iff]

theorem half_toggle {j : ℕ} (x : RingAt (j+1)) :
    bit (x + half j).val j ≠ bit x.val j := by
  rw [ZMod.val_add,half_val,low_bit _ (Nat.lt_succ_self _),bit,bit,
    Nat.add_div_right _ (by positivity)]
  omega

variable {G I : Type} [AddCommGroup G] [DecidableEq I]
  {j : ℕ} {g : I → G} {f : G →+ RingAt (j+1)} {p : I}

theorem comparison (a : Pivot g f p) (hp : f (g p) = half j)
    (z : RingAt (j+1)) {x y : G} (h : y-x ∈ span g) :
    bit (f y + z).val j ≠ bit (f x + z).val j ↔ f y ≠ f x := by
  constructor
  · exact fun ne eq => ne (by rw [eq])
  intro ne
  rcases cosets g f p h with u|u
  · have e := AddMonoidHom.mem_ker.mp (step_zero a u)
    rw [map_sub,sub_eq_zero] at e
    exact (ne e).elim
  · have e := AddMonoidHom.mem_ker.mp (step_zero a u)
    rw [map_sub,sub_eq_zero,map_sub,hp,sub_eq_iff_eq_add] at e
    rw [e,add_comm (half j),add_right_comm]
    exact half_toggle _

def answer (j : ℕ) (x : G) (v : G) (current : RingAt (j+1)) (reply : ℕ) : G :=
  correct x v (decide (reply ≠ bit current.val j))

theorem answer_mem (a : Pivot g f p) (hp : f (g p) = half j)
    (z : RingAt (j+1)) {x y : G} (h : y-x ∈ span g) :
    y - answer j x (g p) (f x + z) (bit (f y + z).val j) ∈ span (step g f p) := by
  apply correct_mem a h
  rw [decide_eq_true_eq,comparison a hp z h]

end GraphCounts.BitLayer.Sparse
