import GraphCounts.RowScales

/-! Finite search for a prime segment and its increasing enumeration. -/
namespace GraphCounts.Decode.Row
open Finset

def candidates (r j : ℕ) :=
  let xs := List.range (2*scale r j+1)
  xs ×ˢ xs

def passes (r m j : ℕ) (z : ℕ × ℕ) : Bool :=
  decide (scale r j ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 2*scale r j ∧
    denominator r*z.2 ≤ (denominator r+1)*z.1 ∧ (primeBand z.1 z.2).card = m)

def searchBand (r m j : ℕ) :=
  ((candidates r j).find? (passes r m j)).getD (0,0)

theorem search_spec {r m : ℕ} (hm : m ≤ r) (j : ℕ) :
    let z := searchBand r m j
    scale r j ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 2*scale r j ∧
      denominator r*z.2 ≤ (denominator r+1)*z.1 ∧ (primeBand z.1 z.2).card = m := by
  obtain ⟨l,u,hl,he,hu,hw,hc⟩ := coordinate_band r m j hm
  have hmem : (l,u) ∈ candidates r j := by
    change (l,u) ∈ (List.range (2*scale r j+1)) ×ˢ (List.range (2*scale r j+1))
    rw [List.mem_product,List.mem_range,List.mem_range]; omega
  have hp : passes r m j (l,u) = true := decide_eq_true ⟨hl,he,hu,hw,hc⟩
  unfold searchBand
  cases e : (candidates r j).find? (passes r m j) with
  | none => exact ((List.find?_eq_none.mp e) _ hmem hp).elim
  | some z =>
    have h := List.find?_some e
    simp only [passes,decide_eq_true_eq] at h
    exact h

theorem candidates_length {j k : ℕ} (r : ℕ) (hj : j ≤ k) :
    (candidates r j).length ≤ (2*((r+1)*256)^(4*2^k)+1)^2 := by
  simp only [candidates,List.length_product,List.length_range,sq]
  have h := Nat.add_le_add_right (scale_bound r hj) 1
  exact Nat.mul_le_mul h h

variable {r m : ℕ} (hm : m ≤ r)
def found (r m j : ℕ) := primeBand (searchBand r m j).1 (searchBand r m j).2

def labelAt (hm : m ≤ r) (z : ℕ × Fin m) :=
  (found r m z.1).orderEmbOfFin (search_spec hm z.1).2.2.2.2 z.2

theorem label_image (j : ℕ) :
    univ.image (fun a => labelAt hm (j,a)) = found r m j :=
  image_orderEmbOfFin_univ (found r m j) (search_spec hm j).2.2.2.2

theorem label_mem (j : ℕ) (a : Fin m) : labelAt hm (j,a) ∈ found r m j :=
  orderEmbOfFin_mem (found r m j) (search_spec hm j).2.2.2.2 a

theorem label_prime (z : ℕ × Fin m) : (labelAt hm z).Prime :=
  (mem_band.mp (label_mem hm z.1 z.2)).2.2

theorem label_injective : Function.Injective (labelAt hm) := by
  have lt (i j : ℕ) (a b : Fin m) (h : i < j) : labelAt hm (i,a) < labelAt hm (j,b) :=
    ((mem_band.mp (label_mem hm i a)).2.1.trans_le (search_spec hm i).2.2.1).trans
      ((scale_separated r h).trans_le ((search_spec hm j).1.trans
        (mem_band.mp (label_mem hm j b)).1))
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((lt i j a b hij).ne he).elim
  · exact congrArg (Prod.mk i)
      (((found r m i).orderEmbOfFin (search_spec hm i).2.2.2.2).injective he)
  · exact ((lt j i b a hji).ne he.symm).elim

theorem label_narrow :
    Narrow (labelAt hm) (fun j => (searchBand r m j).1) (denominator r) := by
  refine ⟨?_,fun j a => (mem_band.mp (label_mem hm j a)).1,?_⟩
  · intro j
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) (denominator r)).trans
      ((Nat.le_self_pow (by positivity : 2^j ≠ 0) (rowBase r)).trans (search_spec hm j).1)
  · intro j a
    exact (Nat.mul_le_mul_left _ (mem_band.mp (label_mem hm j a)).2.1.le).trans
      (search_spec hm j).2.2.2.1

theorem label_perm (j : ℕ) :
    (found r m j).toList.Perm (univ.toList.map (segment (labelAt hm) j)) := by
  have hi : Function.Injective (segment (labelAt hm) j) :=
    fun _ _ e => congrArg Prod.snd (label_injective hm e)
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).map hi)).mpr
  intro x
  rw [mem_toList,← label_image hm]
  simp [segment]

end GraphCounts.Decode.Row
