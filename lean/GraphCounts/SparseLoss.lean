import GraphCounts.SparseRun

namespace GraphCounts.BitLayer.Sparse
open Finset

def Loss (u b : ℕ) := ∀ n v : ℕ, 2^(b+n) ∣ u*v → 2^n ∣ v

theorem Loss.mono {u a b : ℕ} (h : Loss u a) (le : a ≤ b) : Loss u b :=
  fun n v hv => h n v ((Nat.pow_dvd_pow 2 (Nat.add_le_add_right le n)).trans hv)

theorem Loss.mul {u v a b : ℕ} (h : Loss u a) (k : Loss v b) : Loss (u*v) (a+b) := by
  intro n z e
  rw [add_assoc,mul_assoc] at e
  exact k n z (h (b+n) _ e)

theorem choose_loss {M n k : ℕ} (kn : k ≤ n) (nm : n ≤ M) :
    Loss (n.choose k) M.size := by
  by_cases e : n = 0
  · have : k = 0 := by omega
    rw [this,Nat.choose_zero_right]
    intro i v h
    rw [one_mul] at h
    exact (Nat.pow_dvd_pow 2 (Nat.le_add_left _ _)).trans h
  have pos := Nat.pos_of_ne_zero e
  obtain ⟨u,eq,hu⟩ := Factored.split_choose pos kn
  have s := Factored.shift_bound pos kn
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((s.trans nm).trans_lt (Nat.lt_size_self M))
  apply Loss.mono _ lt.le
  intro i v h
  rw [eq,pow_add,mul_assoc,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at h
  exact ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu)).pow_left i).dvd_of_dvd_mul_left h

theorem prod_loss {J : Type} (S : Finset J) (f : J → ℕ) (b : ℕ)
    (h : ∀ j ∈ S, Loss (f j) b) : Loss (∏ j ∈ S, f j) (S.card*b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Loss]
  | @insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,Nat.succ_mul,add_comm]
    exact (h j (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

abbrev Runs := Finset (ℕ × ℕ)

def distance (p : ℕ) (q : ℕ × ℕ) :=
  if p < q.1 then q.1-p-1+q.2 else p-q.1

def outside (D p : ℕ) (q : ℕ × ℕ) :=
  q.1+q.2 ≤ D+1 ∧ (p < q.1 ∨ q.1+q.2 ≤ p)

theorem distance_bounds {D p : ℕ} {q : ℕ × ℕ} (hp : p ≤ D) (h : outside D p q) :
    q.2 ≤ distance p q ∧ distance p q ≤ D := by
  unfold outside at h
  unfold distance
  split <;> omega

theorem run_target {T D p : ℕ} {q : ℕ × ℕ} (hp : p ≤ D) (hT : D ≤ T)
    (h : outside D p q) :
    ((runPoly T q.1 q.2).eval ((T-p:ℕ):ℤ)).natAbs =
      q.2.factorial * (distance p q).choose q.2 := by
  unfold outside at h
  unfold distance
  split
  · next a => exact run_right a (hp.trans hT)
  · rw [run_left (by omega),Nat.sub_sub_self (hp.trans hT)]

end GraphCounts.BitLayer.Sparse
