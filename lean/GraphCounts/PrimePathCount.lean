import GraphCounts.PrimePathRatio
import GraphCounts.PrimeGrid

/-! Count possible original tuples given an intermediate tuple and
its complement. Coordinates being changed are recorded separately.
The other coordinates are unchanged or swapped. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem choose_split (a c : ℕ) : (a+c).choose a * (a.factorial*c.factorial) =
    (a+c).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a c)
  simpa [mul_assoc] using h

theorem choose_pair (a b c d : ℕ) :
    ((a+c).choose a * (b+d).choose b)*(a.factorial*b.factorial*c.factorial*d.factorial) =
      (a+c).factorial*(b+d).factorial := by
  rw [← choose_split a c,← choose_split b d]
  ring

theorem path_ratio {a b c d r E : ℕ}
    (x : a ≤ b+r) (y : b ≤ a+r) (u : c ≤ d+r) (v : d ≤ c+r)
    (l : r*r ≤ E*(min (a+d) (b+c)+1)) :
    (a+d).choose a * (b+c).choose b ≤ 2^(2*E)*((a+c).choose a * (b+d).choose b) := by
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < a.factorial*b.factorial*c.factorial*d.factorial by positivity)
  rw [mul_assoc (2^(2*E)),choose_pair,mul_assoc (a.factorial*b.factorial),
    mul_comm c.factorial,← mul_assoc (a.factorial*b.factorial),choose_pair]
  exact factorial_ratio x y u v l

variable {k : ℕ}
def higher (z v : Vertex k) := univ.filter fun i => v i < z i

def prefixData (z v x : Vertex k) :=
  ((higher z v).filter fun i => x i = v i,
   (higher v z).filter fun i => x i = v i)

def possible (z v x : Vertex k) := ∀ i, x i = z i ∨ x i = v i

theorem prefix_inj {z v x y : Vertex k} (h : possible z v x) (g : possible z v y)
    (e : prefixData z v x = prefixData z v y) : x = y := by
  funext i
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have a : z i ≠ v i → (x i = v i ↔ y i = v i) := by
    intro d
    rcases lt_or_gt_of_ne d with t|t
    · have u := congrArg (fun s : Finset (Fin k) => i ∈ s) r
      simpa [higher,t] using (Iff.of_eq u)
    · have u := congrArg (fun s : Finset (Fin k) => i ∈ s) l
      simpa [higher,t] using (Iff.of_eq u)
  have := h i
  have := g i
  omega

theorem prefix_count {z v : Vertex k} {S : Finset (Vertex k)} {a b : ℕ}
    (h : ∀ x ∈ S, possible z v x ∧ (prefixData z v x).1.card = a ∧
      (prefixData z v x).2.card = b) :
    S.card ≤ (higher z v).card.choose a * (higher v z).card.choose b := by
  rw [← card_powersetCard,← card_powersetCard,← card_product]
  apply card_le_card_of_injOn (prefixData z v)
  · intro x hx
    obtain ⟨_,l,r⟩ := h x hx
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,l⟩,
      mem_powersetCard.mpr ⟨filter_subset _ _,r⟩⟩
  · exact fun _ hx _ hy => prefix_inj (h _ hx).1 (h _ hy).1

theorem path_congestion {z v : Vertex k} {S : Finset (Vertex k)} {a b c d r E : ℕ}
    (h : ∀ x ∈ S, possible z v x ∧ (prefixData z v x).1.card = a ∧
      (prefixData z v x).2.card = b)
    (j : (higher z v).card = a+d) (t : (higher v z).card = b+c)
    (x : a ≤ b+r) (y : b ≤ a+r) (u : c ≤ d+r) (w : d ≤ c+r)
    (l : r*r ≤ E*(min (a+d) (b+c)+1)) :
    S.card ≤ 2^(2*E)*((a+c).choose a * (b+d).choose b) := by
  apply (prefix_count h).trans
  rw [j,t]
  exact path_ratio x y u w l

end GraphCounts.BitLayer.OnePass.Cut
