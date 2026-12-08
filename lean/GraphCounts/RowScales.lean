import GraphCounts.PrimeDensity
import Mathlib.Data.Nat.Log

/-! A common dyadic base for all coordinate bands. The input r bounds
both the required width denominator and the number of values. -/
namespace GraphCounts.Decode.Row
open Finset

def shift (r : ℕ) := Nat.log 2 (r+1) + 8
def denominator (r : ℕ) := 2^shift r
def rowBase (r : ℕ) := denominator r ^ 4
def scale (r j : ℕ) := rowBase r ^ (2^j)

theorem denominator_bounds (r : ℕ) :
    r < denominator r ∧ denominator r ≤ (r+1)*256 := by
  unfold denominator shift
  constructor
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+1)
    exact (lt_trans (Nat.lt_succ_self r) h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))

theorem density_threshold (t : ℕ) (ht : 8 ≤ t) : 8*(2*t+1) ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem scale_eq (r j : ℕ) : scale r j = 2^(2*(2*shift r*2^j)) := by
  unfold scale rowBase denominator
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

theorem coordinate_band (r m j : ℕ) (hm : m ≤ r) :
    ∃ l u, scale r j ≤ l ∧ l ≤ u ∧ u ≤ 2*scale r j ∧
      denominator r*u ≤ (denominator r+1)*l ∧ (primeBand l u).card = m := by
  let t := 2*shift r*2^j
  have hs : 8 ≤ shift r := by unfold shift; omega
  have ht : 2*shift r ≤ t := Nat.le_mul_of_pos_right _ (by positivity)
  have hd : 0 < denominator r := Nat.zero_lt_of_lt (denominator_bounds r).1
  have dv : denominator r ∣ 2^(2*t) := pow_dvd_pow 2 (by omega : shift r ≤ 2*t)
  have he : denominator r*m ≤ 2^t := by
    apply (Nat.mul_le_mul_left _ (hm.trans (denominator_bounds r).1.le)).trans
    unfold denominator
    rw [← pow_add,← two_mul]
    exact Nat.pow_le_pow_right (by decide) ht
  rw [scale_eq]
  exact dyadic_narrow_band (density_threshold t (by omega)) hd dv he

theorem scale_bound {j k : ℕ} (r : ℕ) (hj : j ≤ k) :
    2*scale r j ≤ 2*((r+1)*256)^(4*2^k) := by
  unfold scale rowBase
  rw [← pow_mul]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (denominator_bounds r).2 _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right (by decide) hj)))

theorem scale_separated (r : ℕ) {i j : ℕ} (h : i < j) :
    2*scale r i < scale r j := by
  have hs : 8 ≤ shift r := by unfold shift; omega
  rw [scale_eq,scale_eq, mul_comm,← pow_succ]
  apply Nat.pow_lt_pow_right (by decide)
  have he := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  nlinarith

/-- Each band is enumerated without replacement. Separation makes the
label map injective even across different coordinates. -/
theorem coordinate_labels (r m : ℕ) (hm : m ≤ r) :
    ∃ (l u : ℕ → ℕ) (p : ℕ × Fin m → ℕ),
      Function.Injective p ∧ (∀ z, (p z).Prime) ∧
      (∀ j, scale r j ≤ l j ∧ l j ≤ u j ∧ u j ≤ 2*scale r j ∧
        denominator r*u j ≤ (denominator r+1)*l j ∧
        univ.image (fun a => p (j,a)) = primeBand (l j) (u j)) := by
  classical
  choose l u h using fun j => coordinate_band r m j hm
  let e (j : ℕ) : Fin m ≃ ↥(primeBand (l j) (u j)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (h j).2.2.2.2)).symm
  let p := fun z : ℕ × Fin m => (e z.1 z.2).val
  have mem (j a) : p (j,a) ∈ primeBand (l j) (u j) := (e j a).property
  have lt (i j : ℕ) (a b : Fin m) (hij : i < j) : p (i,a) < p (j,b) :=
    ((mem_band.mp (mem i a)).2.1.trans_le (h i).2.2.1).trans
      ((scale_separated r hij).trans_le ((h j).1.trans (mem_band.mp (mem j b)).1))
  refine ⟨l,u,p,?_,fun z => (mem_band.mp (mem z.1 z.2)).2.2,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((lt i j a b hij).ne he).elim
    · exact congrArg (Prod.mk i) ((e i).injective (Subtype.ext he))
    · exact ((lt j i b a hji).ne he.symm).elim
  · intro j
    refine ⟨(h j).1,(h j).2.1,(h j).2.2.1,(h j).2.2.2.1,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem j a
    · intro hx
      obtain ⟨a,ha⟩ := (e j).surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val ha⟩

theorem narrow_labels (r m : ℕ) (hm : m ≤ r) :
    ∃ (l u : ℕ → ℕ) (p : ℕ × Fin m → ℕ),
      Function.Injective p ∧ (∀ z, (p z).Prime) ∧ Narrow p l (denominator r) ∧
      ∀ j, scale r j ≤ l j ∧ u j ≤ 2*scale r j ∧
        univ.image (fun a => p (j,a)) = primeBand (l j) (u j) := by
  obtain ⟨l,u,p,inj,pr,h⟩ := coordinate_labels r m hm
  have mem (j a) : p (j,a) ∈ primeBand (l j) (u j) := by
    rw [← (h j).2.2.2.2]
    exact mem_image_of_mem _ (mem_univ a)
  refine ⟨l,u,p,inj,pr,⟨?_,fun j a => (mem_band.mp (mem j a)).1,?_⟩,
    fun j => ⟨(h j).1,(h j).2.2.1,(h j).2.2.2.2⟩⟩
  · intro j
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) (denominator r)).trans
      ((Nat.le_self_pow (by positivity : 2^j ≠ 0) (rowBase r)).trans (h j).1)
  · intro j a
    exact (Nat.mul_le_mul_left _ (mem_band.mp (mem j a)).2.1.le).trans (h j).2.2.2.1

end GraphCounts.Decode.Row
