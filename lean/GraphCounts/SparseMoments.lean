import GraphCounts.SparseIsolate

namespace GraphCounts.BitLayer.Sparse
open Finset

variable {T D t k : ℕ} {S : Finset (Fin (D+1))} {x : Vec D t}

theorem reverse_binom {i s : ℕ} (h : i+s ≤ T) :
    (T-s).choose i * T.choose s = T.choose i * (T-i).choose s := by
  have e := Nat.choose_mul (n := T) (k := T-i) (s := s) (by omega) (by omega)
  rw [Nat.choose_symm (by omega : i ≤ T),Nat.choose_symm_of_eq_add
    (show T-s = T-i-s+i by omega),mul_comm (T.choose s)] at e
  exact e.symm

theorem restrict_pascal (hx : onSet S x) (n : ℕ) :
    pascal D t n x = ↑(∑ s ∈ S, n.choose s.val * (x s).val) := by
  change (∑ i, (Nat.fast_choose n i.val : RingAt t) * x i) = _
  simp only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,← Nat.choose_eq_fast_choose]
  symm
  apply sum_subset (subset_univ S)
  intro i _ hi
  rw [hx _ hi,mul_zero]

theorem moment_dvd (hx : onSet S x) (kt : k ≤ t) (i : ℕ) (hT : D+i ≤ T)
    (h : 2^k ∣ (pascal D t (T-i) x).val) :
    (2:ℤ)^k ∣ ∑ s ∈ S, (((T-s.val).choose i : ℕ):ℤ) * ↑(T.choose s.val * (x s).val) := by
  rw [restrict_pascal hx,ZMod.val_natCast,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 kt)] at h
  have e : (2:ℤ)^k ∣ ↑(T.choose i * ∑ s ∈ S, (T-i).choose s.val * (x s).val) := by
    exact_mod_cast (dvd_mul_of_dvd_right h (T.choose i))
  rw [mul_sum,Nat.cast_sum] at e
  convert e using 1
  apply sum_congr rfl
  intro s _
  rw [← Nat.cast_mul,← mul_assoc,reverse_binom (by omega : i+s.val ≤ T),mul_assoc]

/-- Certificate after omitting a single column. Only the total length
and the number of consecutive runs enter the bound. -/
def Covered (S : Finset (Fin (D+1))) (m : ℕ) :=
  ∀ p ∈ S, ∃ R : Runs, R.card ≤ m ∧ (∑ q ∈ R, q.2) < S.card ∧
    (∀ q ∈ R, outside D p.val q) ∧
    ∀ s ∈ S, s ≠ p → ∃ q ∈ R, q.1 ≤ s.val ∧ s.val < q.1+q.2

theorem inverse_dvd {M m n : ℕ} (cov : Covered S m) (hx : onSet S x)
    (large : D+S.card ≤ T) (small : T ≤ M) (kt : m*D.size+M.size+n ≤ t)
    (h : ∀ i < S.card, 2^(m*D.size+M.size+n) ∣ (pascal D t (T-i) x).val) :
    deep n x := by
  intro p
  by_cases hp : p ∈ S
  · obtain ⟨R,num,len,outside,cover⟩ := cov p hp
    apply annihilator_loss outside (Nat.le_of_lt_succ p.isLt)
      (by omega : D ≤ T) small num n (x p).val
    have u := weighted_dvd S (fun s => T-s.val) (fun s => ↑(T.choose s.val * (x s).val))
      ((annihilator_degree R T).trans_lt len) (fun j hj => annihilator_dvd outside large hj)
      (fun i hi => moment_dvd hx kt i (by omega) (h i hi))
    rw [sum_eq_single_of_mem p hp] at u
    · exact u
    · intro s hs ne
      rw [annihilator_zero (by omega : s.val ≤ T) (cover s hs ne),zero_mul]
  rw [hx p hp,ZMod.val_zero]
  exact dvd_zero _

end GraphCounts.BitLayer.Sparse
