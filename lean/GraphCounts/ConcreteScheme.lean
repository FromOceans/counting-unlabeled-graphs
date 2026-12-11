import GraphCounts.LayoutComplete

/-! Construct a common row scale and two auxiliary groups per coordinate. -/
namespace GraphCounts.Decode.Row
open Finset Mark.Joint
variable {m K c t : ℕ}

def commonRadius (m K : ℕ) :=
  radius m (m^K) K + 2*(K+1)*(m^K*m^K+1)

theorem common_ge (m K : ℕ) : m ≤ commonRadius m K :=
  (radius_ge m (m^K) K).trans (Nat.le_add_right _ _)

theorem common_poly (K : ℕ) : NatPolynomial (fun m => commonRadius m K) := by
  have v := NatPolynomial.var
  have h := v.pow K
  exact (v.add ((h.add (.const 1)).mul (.const (2^K+2*K+4)))).add
    ((NatPolynomial.const (2*(K+1))).mul ((h.mul h).add (.const 1)))

variable [NeZero m]

def extendRow (S : Finset ℕ) (x : ↥S → Fin m) (a : ℕ) : Fin m :=
  if h : a ∈ S then x ⟨a,h⟩ else 0

def rowCodes (m K : ℕ) [NeZero m] (S : Finset ℕ) :=
  univ.image (fun x : ↥S → Fin m => code (labelAt (common_ge m K)) S (extendRow S x))

theorem rowCodes_card (S : Finset ℕ) :
    (rowCodes m K S).card = m^S.card := by
  unfold rowCodes
  rw [card_image_of_injective]
  · simp
  · intro x y e
    have h := (code_eq_iff _ (label_prime (common_ge m K))
      (label_injective (common_ge m K)) S _ _).mp e
    funext a
    simpa [extendRow,a.property] using h a.val a.property

theorem mem_rowCodes (S : Finset ℕ) (x : ℕ → Fin m) :
    code (labelAt (common_ge m K)) S x ∈ rowCodes m K S := by
  refine mem_image.mpr ⟨fun a => x a.val,mem_univ _,?_⟩
  apply prod_congr rfl
  intro a ha
  simp [extendRow,ha]

structure Tables (c t K : ℕ) where
  relation : Fin c → Fin t
  schema : Fin t → Finset ℕ
  bounded : ∀ j, schema j ⊆ range K

namespace Tables
variable (T : Tables c t K)

def owner : Fin (c+(K+K)) → Option (Fin t) :=
  Fin.addCases (fun i => some (T.relation i)) (fun _ => none)

def cutoff (m c K : ℕ) : Fin (c+(K+K)) → ℕ :=
  Fin.addCases (fun _ => 0) (Fin.addCases
    (fun a => (searchBand (commonRadius m K) m a.val).1)
    (fun a => (searchBand (commonRadius m K) m a.val).2))

def layout (m : ℕ) [NeZero m] : Layout (c+(K+K)) t where
  block := T.owner
  rows j := rowCodes m K (T.schema j)
  aux i := (initialPrimes (cutoff m c K i)).val

variable [NeZero K]

def coord (K : ℕ) [NeZero K] (a : ℕ) : Fin K := ⟨a%K,Nat.mod_lt _ (NeZero.pos K)⟩

def scheme (m : ℕ) [NeZero m] : Scheme (T.layout m) m (commonRadius m K) where
  hm := common_ge m K
  schema := T.schema
  left a := Fin.natAdd c (Fin.castAdd K (coord K a))
  right a := Fin.natAdd c (Fin.natAdd K (coord K a))
  cut := cutoff m c K
  auxiliary _ _ := rfl
  contains j := mem_rowCodes (T.schema j)

theorem ready : (T.scheme m).Ready := by
  have hk (j) : (T.schema j).card ≤ K := by
    simpa using card_le_card (T.bounded j)
  have hc (j) : ((T.layout m).rows j).card ≤ m^K := by
    change (rowCodes m K (T.schema j)).card ≤ _
    rw [rowCodes_card]
    exact Nat.pow_le_pow_right (NeZero.pos m) (hk j)
  constructor
  · intro j a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact ⟨extendRow _ x,rfl⟩
  · intro j a ha
    have lt := mem_range.mp (T.bounded j ha)
    simp only [scheme,Layout.groups,layout,owner,cutoff,mem_filter,mem_univ,
      Fin.addCases_right,Fin.addCases_left,coord,Nat.mod_eq_of_lt lt]
    all_goals simp
  · intro j
    apply le_trans _ (Nat.le_add_right (radius m (m^K) K) _)
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul (Nat.add_le_add_right (hc j) 1)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (hk j))
        (Nat.mul_le_mul_left 2 (hk j))) 4)
  · intro j
    apply le_trans _ (denominator_bounds (commonRadius m K)).1.le
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (hk j) 1))
      (Nat.add_le_add_right (Nat.mul_le_mul (hc j) (hc j)) 1)

theorem count_tables (bound : ℕ)
    (extra : (Fin (c+(K+K)) → ℕ) → Target (c+(K+K)) → Bool)
    (v : ↥(menuQueries (fun b : Accepted
      (fun n u => (T.scheme m).check n u && extra n u) bound => sizes b.val)) → ℕ)
    (hv : ∀ q, v q = a q.val) :
    (T.layout m).countMenu (fun b : Accepted
      (fun n u => (T.scheme m).check n u && extra n u) bound => sizes b.val)
      (fun b => target b.val) v =
      Nat.card {g : (T.layout m).Assignment // ∃ n u, (∀ i, n i ≤ bound) ∧
        extra n u = true ∧ (T.layout m).Fits n u g} :=
  (T.scheme m).count_filtered T.ready bound extra v hv

end Tables
end GraphCounts.Decode.Row
