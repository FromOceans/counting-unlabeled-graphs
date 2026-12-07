import GraphCounts.Prefix
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The one-mark replacement for the filtering step of Lemma 5.
    Cycle occurrences are indexed by Fin c, so repetitions are retained. -/
namespace GraphCounts.OneMark
open Finset

def mass (P : Finset ℕ) := ∏ p ∈ P, p
def tag (P : Finset ℕ) (p : ℕ) := mass (P.erase p)
def mark (P : Finset ℕ) (t : ℕ) := 2*t*mass P
def Valid (P : Finset ℕ) (t x : ℕ) := ∃ p ∈ P, 2*t*tag P p ∣ x

structure Tags (P : Finset ℕ) (t lo hi : ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  bounds : ∀ p ∈ P, lo ≤ p ∧ p ≤ hi
  pos : 0 < lo
  ordered : lo ≤ hi
  big : 2*hi < t
  tprime : Nat.Prime t

variable {P : Finset ℕ} {t lo hi x p q c : ℕ}

theorem factor (hp : p ∈ P) : p * tag P p = mass P := by
  exact mul_prod_erase P id hp

theorem other (hp : p ∈ P) (hne : p ≠ q) : p ∣ tag P q :=
  dvd_prod_of_mem (fun a => a) (mem_erase.mpr ⟨hne,hp⟩)

theorem prime_product (hp : ∀ a ∈ P, Nat.Prime a)
    (hx : ∀ a ∈ P, a ∣ x) : mass P ∣ x := by
  induction P using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    have h : Nat.Coprime a (mass s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro b hb
      exact (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr
        (by rintro rfl; contradiction)
    rw [mass, prod_insert ha]
    exact h.mul_dvd_of_dvd_of_dvd (hx a (by simp))
      (ih (fun b hb => hp b (by simp [hb])) (fun b hb => hx b (by simp [hb])))

theorem missing (h : Tags P t lo hi) (hx : 0 < x) (small : x < t * mass P)
    (ht : t ∣ x) : ∃ p ∈ P, ¬p ∣ x := by
  by_contra! hall
  have hcop : Nat.Coprime t (mass P) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro a ha
    exact (Nat.coprime_primes h.tprime (h.prime a ha)).mpr
      (by have := (h.bounds a ha).2; have := h.big; omega)
  exact Nat.not_dvd_of_pos_of_lt hx small
    (hcop.mul_dvd_of_dvd_of_dvd ht (prime_product h.prime hall))

theorem valid_unique (h : Tags P t lo hi) (hx : 0 < x) (small : x < t * mass P)
    (_hp : p ∈ P) (hd : 2*t*tag P p ∣ x) : ¬ p ∣ x := by
  have ht : t ∣ x := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left t 2) _) hd
  obtain ⟨q,hq,hmiss⟩ := missing h hx small ht
  by_cases e : q = p
  · exact e ▸ hmiss
  · exact False.elim (hmiss (dvd_trans (dvd_mul_of_dvd_right (other hq e) _) hd))

theorem unique_tag (h : Tags P t lo hi) (hx : 0 < x) (small : x < t * mass P)
    (hp : p ∈ P) (hd : 2*t*tag P p ∣ x)
    (hd' : 2*t*tag P q ∣ x) : p = q := by
  by_contra e
  exact valid_unique h hx small hp hd
    (dvd_trans (dvd_mul_of_dvd_right (other hp e) _) hd')

theorem drop_prime {u v : ℕ} (hu : Nat.Prime u) (hmiss : ¬u ∣ x) :
    Nat.gcd (u*v) x ∣ v := by
  have hco := (hu.coprime_iff_not_dvd.mpr hmiss).symm
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ x) hco).dvd_of_dvd_mul_left
    (Nat.gcd_dvd_left _ _)

theorem marked_factor (hp : p ∈ P) : mark P t = p * (2*t*tag P p) := by
  unfold mark
  rw [← factor hp]
  ring

theorem valid_gcd (h : Tags P t lo hi) (hx : 0 < x) (small : x < t * mass P)
    (hp : p ∈ P) (hd : 2*t*tag P p ∣ x) :
    Nat.gcd (mark P t) x = 2*t*tag P p := by
  rw [marked_factor hp]
  exact Nat.dvd_antisymm (drop_prime (h.prime p hp) (valid_unique h hx small hp hd))
    (Nat.dvd_gcd (dvd_mul_left _ _) hd)

theorem invalid_loss (h : Tags P t lo hi) (hx : 0 < x) (small : x < t * mass P)
    (bad : ¬Valid P t x) : 2*lo*Nat.gcd (mark P t) x ≤ mark P t := by
  by_cases ht : t ∣ x
  · obtain ⟨p,hp,hm⟩ := missing h hx small ht
    rw [marked_factor hp]
    let v := 2*t*tag P p
    have hv : v ≠ 0 := by
      have hpos : 0 < mark P t := by unfold mark; nlinarith
      rw [marked_factor hp] at hpos
      change 0 < p*v at hpos
      intro he
      simp [he] at hpos
    have hs : 2 * Nat.gcd (p*v) x ≤ v := by
      by_contra! hlt
      have eq := Nat.eq_of_dvd_of_lt_two_mul hv (drop_prime (h.prime p hp) hm) hlt
      have hvx : v ∣ x := eq.symm ▸ Nat.gcd_dvd_right (p*v) x
      exact bad ⟨p,hp,hvx⟩
    calc
      _ = lo * (2 * Nat.gcd (p*v) x) := by unfold v; ring
      _ ≤ p*v := Nat.mul_le_mul (h.bounds p hp).1 hs
  · have he : mark P t = t * (2*mass P) := by unfold mark; ring
    rw [he]
    have hpos : 0 < 2*mass P := by
      have : 0 < t * mass P := hx.trans small
      exact Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_left this)
    exact Nat.mul_le_mul (by have := h.big; have := h.ordered; omega)
      (Nat.le_of_dvd hpos (drop_prime h.tprime ht))

def score (P : Finset ℕ) (t : ℕ) (xs : Fin c → ℕ) :=
  ∑ i, Nat.gcd (mark P t) (xs i)

theorem threshold (h : Tags P t lo hi) (xs : Fin c → ℕ)
    (hx : ∀ i, 0 < xs i) (small : ∀ i, xs i < t * mass P)
    (close : 2*c*hi < 2*c*lo + hi) :
    c * mark P t ≤ hi * score P t xs ↔ ∀ i, Valid P t (xs i) := by
  let d := mark P t
  let g (i : Fin c) := Nat.gcd d (xs i)
  have good (i : Fin c) (v : Valid P t (xs i)) : lo * g i ≤ d ∧ d ≤ hi * g i := by
    obtain ⟨p,hp,hv⟩ := v
    have he : d = p * g i := by
      unfold g d
      rw [valid_gcd h (hx i) (small i) hp hv, marked_factor hp]
    exact ⟨le_trans (Nat.mul_le_mul_right _ (h.bounds p hp).1) he.ge,
      le_trans he.le (Nat.mul_le_mul_right _ (h.bounds p hp).2)⟩
  change c*d ≤ hi * ∑ i, g i ↔ _
  constructor
  · intro pass
    by_contra! fail
    obtain ⟨j,hj⟩ := fail
    have pt (i : Fin c) : (2*lo)*g i + (if i = j then d else 0) ≤ 2*d := by
      by_cases he : i = j
      · subst i
        simp only [if_true]
        have hq : 2*lo*g j ≤ d := invalid_loss h (hx j) (small j) hj
        omega
      · rw [if_neg he, add_zero]
        by_cases hvalid : Valid P t (xs i)
        · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (good i hvalid).1
        · have hq : 2*lo*g i ≤ d := invalid_loss h (hx i) (small i) hvalid
          omega
    have total := sum_le_sum (s := univ) (fun i _ => pt i)
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_univ j),
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
    have hd : 0 < d := by
      have ho := (hx j).trans (small j)
      unfold d mark
      nlinarith
    nlinarith only [Nat.mul_le_mul_left (2*lo) pass, Nat.mul_le_mul_left hi total,
      Nat.mul_lt_mul_of_pos_right close hd]
  · intro ok
    have total := sum_le_sum (s := univ) (fun i _ => (good i (ok i)).2)
    rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at total

end GraphCounts.OneMark

namespace GraphCounts.OneMark
open Finset
variable {P : Finset ℕ} {p : ℕ}

def packed (P : Finset ℕ) (s : ℕ → ℕ) := ∑ q ∈ P, tag P q * s q

theorem packed_mod (s : ℕ → ℕ) (hp : p ∈ P) :
    packed P s ≡ tag P p * s p [MOD p] := by
  have hd : p ∣ ∑ q ∈ P.erase p, tag P q * s q := by
    apply dvd_sum
    intro q hq
    exact dvd_mul_of_dvd_left (other hp (mem_erase.mp hq).1.symm) _
  rw [packed, ← add_sum_erase _ _ hp]
  simpa only [Nat.add_zero] using
    (Nat.ModEq.refl (tag P p * s p)).add (Nat.modEq_zero_iff_dvd.mpr hd)

/-- Simultaneously covers recovery of group sizes and of group cycle counts. -/
theorem recover (pr : ∀ q ∈ P, Nat.Prime q) (s r : ℕ → ℕ)
    (hs : ∀ q ∈ P, s q < q) (hr : ∀ q ∈ P, r q < q)
    (he : packed P s = packed P r) (hp : p ∈ P) : s p = r p := by
  have hc : Nat.Coprime p (tag P p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    exact (Nat.coprime_primes (pr p hp) (pr q hq')).mpr hne.symm
  have hm := packed_mod s hp
  rw [he] at hm
  exact (Nat.ModEq.cancel_left_of_coprime hc
    (hm.symm.trans (packed_mod r hp))).eq_of_lt_of_lt (hs _ hp) (hr _ hp)

/-- Closeness condition used in the manuscript, with denominators cleared. -/
theorem close_of_interval {n c lo hi : ℕ} (hlo : 0 < lo) (ho : lo ≤ hi)
    (hc : c ≤ n) (h : 4*n*hi ≤ (4*n+1)*lo) :
    2*c*hi < 2*c*lo + hi := by
  nlinarith [Nat.mul_le_mul_right hi hc, Nat.mul_le_mul (Nat.zero_le (n-c)) ho,
    Nat.mul_le_mul_right hi hc, Nat.sub_add_cancel hc,
    congrArg (fun x => x*hi) (Nat.sub_add_cancel hc),
    congrArg (fun x => x*lo) (Nat.sub_add_cancel hc)]

end GraphCounts.OneMark
