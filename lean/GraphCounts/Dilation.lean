import GraphCounts.Anchors

/-! Removing weights by dilation, on lists of cycle lengths (Lemma 5). -/
namespace GraphCounts.Decode

def dilate (t : ℕ) (L : List ℕ) := L.map (t * ·)

/-- At each occurrence count its possible rotations and the remaining
occurrences of the same length. Multiplication gives the centralizer factor. -/
def z : List ℕ → ℕ
  | [] => 1
  | x :: L => x * (L.count x + 1) * z L

theorem multiplicity (t x : ℕ) (L : List ℕ) (ht : 0 < t) :
    (dilate t L).count (t*x) = L.count x :=
  List.count_map_of_injective L (t * ·) (fun _ _ h => Nat.mul_left_cancel ht h) x

theorem z_dilate (t : ℕ) (L : List ℕ) (ht : 0 < t) :
    z (dilate t L) = t^L.length * z L := by
  induction L with
  | nil => simp [dilate,z]
  | cons x L ih =>
    change t*x * ((dilate t L).count (t*x) + 1) * z (dilate t L) = _
    rw [multiplicity t x L ht,ih,List.length_cons,pow_succ,z]
    ring

theorem F_max (t : ℕ) (L : List ℕ) (ht : 0 < t) :
    F t L = t*L.length ↔ ∃ R, L = dilate t R := by
  have bound (R : List ℕ) : F t R ≤ t*R.length := by
    induction R with
    | nil => simp [F]
    | cons x R ih =>
      change Nat.gcd t x + F t R ≤ _
      rw [List.length_cons,Nat.mul_succ]
      have := Nat.gcd_le_left x ht
      omega
  constructor
  · induction L with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons x L ih =>
      intro h
      change Nat.gcd t x + F t L = t*(x::L).length at h
      rw [List.length_cons,Nat.mul_succ] at h
      have ha := bound L
      have hb := Nat.gcd_le_left x ht
      obtain ⟨R,rfl⟩ := ih (by omega)
      obtain ⟨y,rfl⟩ := Nat.gcd_eq_left_iff_dvd.mp (show Nat.gcd t x = t by omega)
      exact ⟨y::R,rfl⟩
  · rintro ⟨R,rfl⟩
    induction R with
    | nil => rfl
    | cons y R ih =>
      change Nat.gcd t (t*y) + F t (dilate t R) = t*((dilate t R).length + 1)
      rw [Nat.gcd_eq_left (dvd_mul_right _ _),ih,Nat.mul_succ,add_comm]

theorem F_coprime (t e : ℕ) (L : List ℕ) (h : t.Coprime e) :
    F e (dilate t L) = F e L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change Nat.gcd e (t*x) + F e (dilate t L) = Nat.gcd e x + F e L
    rw [ih,Nat.gcd_comm e (t*x),h.gcd_mul_left_cancel,Nat.gcd_comm]

theorem F_dilate (t x : ℕ) (R : List ℕ) :
    F (t*x) (dilate t R) = t * F x R := by
  induction R with
  | nil => simp [F,dilate]
  | cons y R ih =>
    change Nat.gcd (t*x) (t*y) + F (t*x) (dilate t R) = t*(Nat.gcd x y + F x R)
    rw [ih,Nat.gcd_mul_left,mul_add]

theorem G_dilate (t : ℕ) (L R : List ℕ) :
    G (dilate t L) (dilate t R) = t*G L R := by
  induction L with
  | nil => simp [G,dilate]
  | cons x L ih =>
    change F (t*x) (dilate t R) + G (dilate t L) (dilate t R) = t*(F x R + G L R)
    rw [F_dilate,ih,mul_add]

theorem odd_F (L : List ℕ) : oddCount L + F 2 L = 2*L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h : x%2 + Nat.gcd 2 x = 2 := by
      rw [Nat.gcd_rec 2 x]
      rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with he|he <;> rw [he] <;> decide
    change x%2 + oddCount L + (Nat.gcd 2 x + F 2 L) = _
    rw [List.length_cons]
    omega

theorem odd_dilate (t : ℕ) (L : List ℕ) (ht : t%2 = 1) :
    oddCount (dilate t L) = oddCount L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change (t*x)%2 + oddCount (dilate t L) = x%2 + oddCount L
    rw [Nat.mul_mod,ht,one_mul,Nat.mod_mod,ih]

theorem energy_dilate (t : ℕ) (L : List ℕ) (ht : t%2 = 1) :
    energy (dilate t L) = t*energy L + (t/2)*oddCount L := by
  have hh := energy_eq (dilate t L)
  rw [G_dilate,odd_dilate t L ht,← energy_eq] at hh
  nlinarith only [hh,congrArg (fun k => k*oddCount L) (show t = 2*(t/2)+1 by omega)]

end GraphCounts.Decode

namespace GraphCounts.Decode
open Finset

/-- Horner representation of a polynomial with the lowest power first. -/
theorem pack_sum (b D : ℕ) (f : ℕ → ℕ) :
    pack b (List.ofFn (fun i : Fin D => f i.val)) = ∑ i ∈ range D, b^i * f i := by
  induction D generalizing f with
  | zero => simp [pack]
  | succ D ih =>
    rw [List.ofFn_succ,pack,sum_range_succ']
    change f 0 + b * pack b (List.ofFn (fun i : Fin D => f (i.val+1))) = _
    rw [ih (fun i => f (i+1)),mul_sum]
    simp only [pow_succ',mul_assoc,pow_zero,one_mul]
    rw [add_comm]

/-- The unweighted histogram is recovered from one weighted sum. -/
theorem histogram {α : Type} (s : Finset α) (e : α → ℕ) (D b : ℕ)
    (he : ∀ x ∈ s, e x < D) (hb : s.card < b) (i : ℕ) (hi : i < D) :
    ((∑ x ∈ s, b^(e x)) / b^i) % b = (s.filter (fun x => e x = i)).card := by
  let f := fun j => (s.filter (fun x => e x = j)).card
  have hh : (∑ x ∈ s, b^(e x)) = pack b (List.ofFn (fun j : Fin D => f j.val)) := by
    rw [pack_sum,← sum_fiberwise_of_maps_to' (g := e)
      (t := range D) (fun x hx => mem_range.mpr (he x hx)) (fun j => b^j)]
    apply sum_congr rfl
    intro j _
    rw [sum_const,smul_eq_mul,mul_comm]
  have hf : ∀ x ∈ List.ofFn (fun j : Fin D => f j.val), x < b := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact lt_of_le_of_lt (card_filter_le _ _) hb
  rw [hh,read_digit (by omega) _ hf,List.getElem?_ofFn,dif_pos hi]
  rfl

end GraphCounts.Decode
