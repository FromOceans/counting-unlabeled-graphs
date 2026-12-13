import GraphCounts.VerifierBounds

/-! Elementary trial division suffices on the polynomial ranges used by
both prime searches. Count modulus tests even when a scan can stop early. -/
namespace GraphCounts.Decode.Trial
open Finset Mark.Joint Row Row.Tables

def prime (x : ℕ) := decide (2 ≤ x) && (List.range x).all fun i =>
  decide (i < 2 ∨ x % i ≠ 0)

theorem prime_iff (x : ℕ) : prime x = true ↔ x.Prime := by
  simp only [prime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.prime_def_lt',Nat.dvd_iff_mod_eq_zero]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i hi hx => (h i hx).resolve_left (not_lt.mpr hi)
  · intro h i hi
    exact or_iff_not_imp_left.mpr (fun e => h i (le_of_not_gt e) hi)

def tag (m : ℕ) := ((List.range (2*m+1)).filter fun x =>
  prime x && decide (m < x)).headD 0

theorem tag_eq (m : ℕ) : tag m = nextTag m := by
  unfold tag nextTag
  apply congrArg (fun l : List ℕ => l.headD 0)
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [prime_iff]

def primes (b : ℕ) := (range b).filter fun i => prime i = true

theorem primes_eq (b : ℕ) : primes b = initialPrimes b := by
  ext i
  simp [primes,initialPrimes,prime_iff]

def check (r m j : ℕ) (z : ℕ × ℕ) :=
  decide (scale r j ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 2*scale r j ∧
    denominator r*z.2 ≤ (denominator r+1)*z.1 ∧ (primes z.2 \ primes z.1).card = m)

def band (r m j : ℕ) := ((candidates r j).find? (check r m j)).getD (0,0)

theorem band_eq (r m j : ℕ) : band r m j = searchBand r m j := by
  have e : check r m j = passes r m j := by
    funext z
    simp [check,passes,primes_eq,primeBand]
  rw [band,e,searchBand]

def scan (b : ℕ) := ∑ x ∈ range b, (List.range x).length

theorem scan_le {b R : ℕ} (h : b ≤ R) : scan b ≤ R*R := by
  have e (i : ℕ) (hi : i ∈ range b) : (List.range i).length ≤ R := by
    rw [List.length_range]
    exact (mem_range.mp hi).le.trans h
  apply (sum_le_sum e).trans
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

def bandWork (r j : ℕ) :=
  ((candidates r j).map fun z => scan z.1 + scan z.2).sum

def bandCap (K m : ℕ) := (endpoint m K + 1)^2 * (2*(endpoint m K * endpoint m K))

theorem band_poly (K : ℕ) : NatPolynomial (bandCap K) := by
  have e : NatPolynomial (fun m => endpoint m K) :=
    (NatPolynomial.const 2).mul ((((common_poly K).add (.const 1)).mul
      (.const 256)).pow (4*2^K))
  exact ((e.add (.const 1)).square).mul ((NatPolynomial.const 2).mul (e.mul e))

theorem band_le {K j : ℕ} (m : ℕ) (hj : j < K) :
    bandWork (commonRadius m K) j ≤ bandCap K m := by
  let r := commonRadius m K
  let R := endpoint m K
  have e := scale_bound r hj.le
  have a (z : ℕ × ℕ) (hz : z ∈ candidates r j) : scan z.1 + scan z.2 ≤ 2*(R*R) := by
    rcases z with ⟨x,y⟩
    simp only [candidates,List.mem_product,List.mem_range,Nat.lt_succ_iff] at hz
    rw [two_mul]
    exact Nat.add_le_add (scan_le (hz.1.trans e)) (scan_le (hz.2.trans e))
  have aux (l : List (ℕ × ℕ)) (h : ∀ z ∈ l, z ∈ candidates r j) :
      (l.map fun z => scan z.1 + scan z.2).sum ≤ l.length*(2*(R*R)) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (a z (h z (by simp)))
  exact (aux _ (fun _ h => h)).trans (Nat.mul_le_mul_right _ (candidates_length r hj.le))

variable {k : ℕ} (n : Fin k → ℕ)

def tagWork (i : Fin k) := scan (2*(planBase n)^(2^i.val)+1)

theorem tag_le (i : Fin k) : tagWork n i ≤ scaleBound k (totalSize n) ^ 2 := by
  rw [sq]
  apply scan_le
  have hb : 0 < planBase n := by unfold planBase; omega
  have a := Nat.mul_le_mul (show (2 : ℕ) ≤ 2+2^k from Nat.le_add_right _ _)
    (Nat.pow_le_pow_right hb (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le))
  change 2*planBase n ^ (2^i.val)+1 ≤ (2+2^k)*planBase n ^ (2^k)+2
  omega

end GraphCounts.Decode.Trial

namespace GraphCounts.UnaryVerifier
open Decode Decode.Trial Decode.Row Finset Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def trialCharge (n : ℕ) :=
  (∑ j : Fin 6, bandWork (commonRadius (V.steps n+1) 6) j.val) +
  ∑ b : V.Targets n, ∑ i : Fin V.groups, tagWork (sizes b.val) i

noncomputable def trialBudget (n : ℕ) :=
  6 * bandCap 6 (V.steps n+1) + V.candidates n * (V.groups * (V.mergeCap n)^2)

theorem trial_poly : NatPolynomial V.trialBudget :=
  ((NatPolynomial.const 6).mul ((band_poly 6).comp (V.steps_poly.add (.const 1)))).add
    (V.candidates_poly.mul ((NatPolynomial.const V.groups).mul V.mergeCap_poly.square))

theorem trial_le (n : ℕ) : V.trialCharge n ≤ V.trialBudget n := by
  apply Nat.add_le_add
  · apply (sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 6))) =>
      band_le (V.steps n+1) j.isLt)).trans
    simp
  · have h (b : V.Targets n) (_ : b ∈ univ) :
        (∑ i : Fin V.groups, tagWork (sizes b.val) i) ≤ V.groups * (V.mergeCap n)^2 := by
      have a : scaleBound V.groups (totalSize (sizes b.val)) ≤ V.mergeCap n :=
        (Nat.le_add_left _ _).trans (V.pool_le_cap n b)
      apply (sum_le_sum (fun i _ => (tag_le (sizes b.val) i).trans (Nat.pow_le_pow_left a 2))).trans
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact le_rfl
    apply (sum_le_sum h).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Tableau.Tape.GridClause.Layout.Joint.Source.Certificate.terms_le
      V.codec n (V.length n) V.start V.accept V.rule V.steps)

end GraphCounts.UnaryVerifier
