import GraphCounts.SparseLayer

/-! Supply all four pieces of input to the sparse decoder using the
two-sided cycle estimates. Missing small degrees are identically zero. -/
namespace GraphCounts.BitLayer.Sparse
open Excess Finset
variable (B : ℕ → ℕ) {d k : ℕ}

def extendColumn (f : ℕ → ℕ → ℕ) (d i : ℕ) := if d < i then f d (i-d) else 0

/-- Even when the relaxed dual is small, each nontrivial cycle contributes
at least one, and forced transpositions contribute pairwise. -/
def firstFree (d k : ℕ) := max (startAt B d k) (Taper.zeros d (k-1))

def residue (d k : ℕ) :=
  if startAt B d k < Taper.zeros d (k-1) then 0 else lowValue B d k

def endpoints (B : ℕ → ℕ) (d : ℕ) : Frame :=
  ⟨extendColumn (firstFree B) d,extendColumn (heightAt B) d,
    extendColumn (offset B) d,extendColumn (residue B) d⟩

theorem low_residues {a b n : ℕ} (h : ∀ i < n, bit a i = bit b i) :
    a % 2^n = b % 2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [← join_bit,← join_bit,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem residue_ok (hk : 1 ≤ k) (h : k ≤ d) :
    residue B d k % 2^firstFree B d k = Short.reduced d (d+k) % 2^firstFree B d k := by
  unfold residue firstFree
  split
  · next a =>
    rw [max_eq_right a.le,Nat.zero_mod]
    have z := (Triangle.fits_graph d (k-1) (by omega)).1
    change 2^Taper.zeros d (k-1) ∣ Short.reduced d (Taper.col d (k-1)) at z
    rw [Taper.col,show d+1+(k-1) = d+k by omega] at z
    exact (Nat.mod_eq_zero_of_dvd z).symm
  · next a =>
    rw [max_eq_left (le_of_not_gt a)]
    exact low_residues (fun j hj => first_bits B h hj)

theorem endpoints_ok (hd : 1 ≤ d) :
    (endpoints B d).Sound (2*d) (Short.reduced d) := by
  intro i hi
  simp only [endpoints,extendColumn]
  by_cases h : d < i
  · simp only [if_pos h]
    have e := Nat.add_sub_of_le h.le
    constructor
    · have u := residue_ok (d := d) (k := i-d) B (by omega) (by omega)
      rwa [e] at u
    · rw [offset_ok B d (i-d) (by omega) (by omega)]
      have v := split_at d (i-d) (cutoff (B d) d (i-d))
      rw [e] at v
      exact v
  · simp only [if_neg h,Factored.reduced_vanish hd (le_of_not_gt h)]
    exact ⟨trivial,0,by decide,rfl⟩

theorem family_bits (hk : k ≤ d) :
    (Extremal.familySize d k).size ≤ d.size*(d+k)+1 := by
  rw [Extremal.size_ok]
  have a := (Extremal.family d k).card_le_univ
  rw [Fintype.card_perm,Fintype.card_fin] at a
  apply Nat.size_le.mpr
  exact (a.trans (Taper.paired (d := d) (by omega))).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem threshold_le (hk : k ≤ d) (n : ℕ) : threshold k (d-k) n ≤ 2*d^2 := by
  let r := d-k
  have a : Excess.slope k r ≤ 6*r := by unfold Excess.slope; omega
  have b : 2*k*(k+1)+Excess.slope k r*r ≤ 8*d^2 := by
    have e : d = k+r := by unfold r; omega
    rw [e]
    nlinarith only [Nat.mul_le_mul_right r a,Nat.le_self_pow (by decide : 2 ≠ 0) k,
      Nat.zero_le (r^2),Nat.zero_le (k*r)]
  unfold threshold
  unfold r at b
  omega

theorem height_le (hd : 1 ≤ d) (hk : k ≤ d) : heightAt B d k ≤ 5*d^2 := by
  have a := family_bits hk
  have b := threshold_le hk (B d)
  have l : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have u : d.size*(d+k)+1+2*d^2 ≤ 5*d^2 := by
    nlinarith [Nat.mul_le_mul l (show d+k ≤ 2*d by omega)]
  unfold heightAt cutoff
  omega

theorem top_bound (hd : 1 ≤ d) : (endpoints B d).top (2*d) ≤ 5*d^2 := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have := mem_range.mp hi
  simp only [endpoints,extendColumn]
  split
  · exact height_le B hd (by omega)
  · omega

end GraphCounts.BitLayer.Sparse
