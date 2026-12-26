import GraphCounts.WindowInformation

/-! Leave space between successive rounds so the argument that probes
a column has the same residue as its support. Only bits in the specified
window are requested. -/
namespace GraphCounts.BitLayer.Triangle
open Taper (col zeros)

def baseOrder (d : ℕ) := 64*(d+1)^2 + 3*d^4
def page (d : ℕ) := baseOrder d / stride d + 1
def sample (d i h : ℕ) := col d i + (page d+h)*stride d
def active (d i h : ℕ) := zeros d i ≤ h ∧ h < top d i
instance (d i h : ℕ) : Decidable (active d i h) := by unfold active; infer_instance

theorem base_mono : StrictMono baseOrder := by
  apply strictMono_nat_of_lt_succ
  intro d
  unfold baseOrder
  nlinarith [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3)]

theorem col_lt {d i : ℕ} (b : i < d) : col d i < stride d :=
  (show col d i ≤ 2*d by unfold col; omega).trans_lt (Nat.lt_size_self _)

theorem step_le {d : ℕ} (b : 1 ≤ d) : stride d ≤ 4*d := by
  have u : 0 < (2*d).size := Nat.size_pos.mpr (by omega)
  have e : 2^((2*d).size-1) ≤ 2*d := Nat.lt_size.mp (by omega)
  unfold stride
  rw [← Nat.sub_add_cancel (show 1 ≤ (2*d).size by omega),pow_succ]
  omega

theorem top_bound {d i : ℕ} (b : i < d) : top d i ≤ 3*d^2+3*d+1 := by
  have e : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have u : Taper.slope d ≤ 2*d+2 := by unfold Taper.slope; omega
  have s : top d i ≤ Taper.beginAt d (i+1) := by
    have := sharp_saving d i
    unfold top
    omega
  apply s.trans
  rw [Taper.beginAt,if_neg (Nat.succ_ne_zero _),Taper.extra]
  nlinarith only [Nat.mul_le_mul_right d e,Nat.mul_le_mul u b]

theorem interval {d i h : ℕ} (b : i < d) (u : h < top d i) :
    baseOrder d ≤ sample d i h ∧ sample d i h < baseOrder (d+1) := by
  have s := col_lt b
  have q := Nat.mod_add_div (baseOrder d) (stride d)
  have r := Nat.mod_lt (baseOrder d) (show 0 < stride d by omega)
  rw [Nat.mul_comm (stride d)] at q
  unfold sample page
  rw [add_mul,Nat.succ_mul]
  constructor
  · omega
  · have w := Nat.mul_le_mul (show h+2 ≤ 3*d^2+3*d+2 by have := top_bound b; omega)
      (step_le (show 1 ≤ d by omega))
    have y : baseOrder d + (h+2)*stride d ≤ baseOrder (d+1) := by
      unfold baseOrder
      nlinarith only [w,Nat.zero_le d,Nat.zero_le (d^2)]
    rw [add_mul] at y
    omega

theorem distinct {d i h e j k : ℕ} (a : i < d) (b : h < top d i)
    (u : j < e) (v : k < top e j) (z : sample d i h = sample e j k) :
    d = e ∧ i = j ∧ h = k := by
  obtain ⟨l,r⟩ := interval a b
  obtain ⟨x,y⟩ := interval u v
  have f : d = e := by
    rcases lt_trichotomy d e with w|w|w
    · exact False.elim ((not_lt_of_ge ((base_mono.monotone w).trans (x.trans_eq z.symm))) r)
    · exact w
    · exact False.elim ((not_lt_of_ge ((base_mono.monotone w).trans (l.trans_eq z))) y)
  subst e
  have g := congrArg (· % stride d) z
  simp only [sample,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (col_lt a),
    Nat.mod_eq_of_lt (col_lt u)] at g
  have q : i = j := Nat.add_left_cancel g
  subst j
  unfold sample at z
  have t := Nat.eq_of_mul_eq_mul_right (show 0 < stride d from Nat.two_pow_pos _)
    (Nat.add_left_cancel z)
  exact ⟨rfl,rfl,Nat.add_left_cancel t⟩

theorem limits {d i h : ℕ} (b : i < d) (v : h < top d i) :
    64*(d+1)^2 ≤ sample d i h ∧ sample d i h+1 ≤ 2^(5*(d+1)) := by
  obtain ⟨l,u⟩ := interval b v
  refine ⟨(Nat.le_add_right _ _).trans l,?_⟩
  calc
    _ ≤ baseOrder (d+1) := u
    _ ≤ 64*(d+1)^4 := by
      unfold baseOrder
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^4)]
    _ ≤ 2^6*(2^d)^4 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left Nat.lt_two_pow_self 4)
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

end GraphCounts.BitLayer.Triangle
