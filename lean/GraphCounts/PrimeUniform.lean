import GraphCounts.PrimeCertificate

/-! One integer parameter supplies every factorial certificate.
The square comes from (i+1)(2b-i) ≤ (b+1)^2. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def costBits (d : ℕ) := (4*(2*d).size+1).size
def headroom (d q : ℕ) :=
  let L := q+costBits d+1
  L*2^L

theorem factorial_room (q e r z : ℕ) (a : z ≤ 2^e)
    (h : (q+e+1)*2^(q+e+1) ≤ r) : 2^(q*r)*z^r ≤ r.factorial := by
  let L := q+e+1
  have l : 2^L ≤ r := (Nat.le_mul_of_pos_left _ (show 0 < L by unfold L; omega)).trans h
  have u : (q+e)*r ≤ L*(r-2^L) := by
    rw [Nat.mul_sub]
    have s : L*r = (q+e)*r+r := by rw [show L = q+e+1 from rfl,Nat.succ_mul]
    change L*2^L ≤ r at h
    omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a r)).trans
  rw [← pow_mul,← pow_add,← add_mul]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) u).trans
  rw [pow_mul]
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
    (Nat.factorial_mul_pow_sub_le_factorial l)

def marks (d b q i : ℕ) := (2*b-i)/q+1+headroom d q

theorem marks_cost {q d b i : ℕ} (v : 0 < q) (a : b ≤ d) (h : i < 2*b) :
    2^(2*b-i)*(4*(i+1).size+1)^(marks d b q i) ≤ (marks d b q i).factorial := by
  have u : 2*b-i ≤ q*marks d b q i :=
    (Nat.lt_mul_div_succ _ v).le.trans (Nat.mul_le_mul_left q (Nat.le_add_right _ _))
  have x : 4*(i+1).size+1 ≤ 2^costBits d := by
    apply le_trans _ (Nat.lt_size_self (4*(2*d).size+1)).le
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size (by omega))) _
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u)).trans
    (factorial_room q (costBits d) _ _ x (Nat.le_add_left _ _))

theorem cross_bound {b i : ℕ} (h : i < 2*b) :
    (i+1)*(2*b-i) ≤ (b+1)^2 := by
  have e : (i+1)*(2*b-i)+(i+1)*i = (i+1)*(2*b) := by
    rw [← mul_add,Nat.sub_add_cancel h.le]
  rcases le_total i b with u|u
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
    nlinarith
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
    nlinarith

theorem marks_fit {q d b i : ℕ} (v : 0 < q) (h : i < 2*b)
    (l : b+1+q*(7+2*headroom d q) ≤ (q*d).sqrt) :
    5*b+(i+1)*marks d b q i ≤ d := by
  let H := headroom d q
  have z := Nat.le_sqrt'.mp l
  have m := Nat.mul_le_mul_left (i+1) (Nat.mul_div_le (2*b-i) q)
  have c := m.trans (cross_bound h)
  have y := Nat.mul_le_mul_right (q*(1+H)) (show i+1 ≤ 2*b by omega)
  apply Nat.le_of_mul_le_mul_left _ v
  apply le_trans _ z
  change q*(5*b+(i+1)*((2*b-i)/q+1+H)) ≤ (b+1+q*(7+2*H))^2
  nlinarith only [c,y,Nat.zero_le (q*(7+2*H))]

theorem uniform_bound (n m d b q : ℕ) (v : n ≤ 2^(2*d)) (u : b ≤ d)
    (a : 0 < q) (l : b+1+q*(7+2*headroom d q) ≤ (q*d).sqrt) :
    (evaluate n m).2.size ≤ limit d b ∧ calls n m ≤ limit d b :=
  certified_bound n m d b (marks d b q) v u
    (fun _ h => ⟨marks_fit a h l,marks_cost a u h⟩)

end GraphCounts.BitLayer.OnePass.Cut
