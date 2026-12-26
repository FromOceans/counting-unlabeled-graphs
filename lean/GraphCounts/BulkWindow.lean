import GraphCounts.ExcessBulk

namespace GraphCounts.BitLayer.Excess
open Sparse

variable (B : ℕ → ℕ) {d k : ℕ}

/-- Above this point all digits follow from the same subtotal. -/
def roof (d k : ℕ) := if d-k ≤ B d+2 then 0 else heightAt B d k

def known (d k : ℕ) := bulk d k (B d)

def lowerPart (K : Extremal.Table) (d k : ℕ) :=
  if firstFree B d k = lowCut d k (B d) then K d k else 0

theorem roof_le (d k : ℕ) : roof B d k ≤ heightAt B d k := by unfold roof; split <;> omega

theorem upper_valid (p : 1 ≤ k) (b : k ≤ d) :
    ∃ R < 2^roof B d k, Short.reduced d (d+k) = known B d k + R := by
  unfold roof known
  split
  · next h => exact ⟨0,Nat.two_pow_pos _,by rw [bulk_full h,add_zero]⟩
  · have l := offset_le_bulk B d k
    rw [offset_ok B d k p b] at l
    have v := bulk_le d k (B d)
    obtain ⟨R,r,t⟩ := split_at d k (cutoff (B d) d k)
    unfold heightAt
    exact ⟨Short.reduced d (d+k)-bulk d k (B d),by omega,by omega⟩

theorem lower_valid (p : 1 ≤ k) (b : k ≤ d) :
    lowerPart B (known B) d k % 2^firstFree B d k =
      Short.reduced d (d+k) % 2^firstFree B d k := by
  unfold lowerPart
  split
  · next h =>
    rw [h,known,bulk_low,low_residue _ b]
  · next h =>
    have e : Sparse.residue B d k = 0 := by
      unfold Sparse.residue lowValue
      unfold firstFree startAt at h
      unfold startAt
      split_ifs <;> omega
    rw [← Sparse.residue_ok B p b,e]

def bulkFrame (d : ℕ) : Frame :=
  ⟨extendColumn (firstFree B) d,extendColumn (roof B) d,
   extendColumn (known B) d,extendColumn (lowerPart B (known B)) d⟩

theorem bulk_sound (hd : 1 ≤ d) : (bulkFrame B d).Sound (2*d) (Short.reduced d) := by
  intro i hi
  simp only [bulkFrame,extendColumn]
  by_cases h : d < i
  · simp only [if_pos h]
    have e := Nat.add_sub_of_le h.le
    have p : 1 ≤ i-d := by omega
    have b : i-d ≤ d := by omega
    have l := lower_valid B p b
    have u := upper_valid B p b
    rw [e] at l u
    exact ⟨l,u⟩
  · simp only [if_neg h,Factored.reduced_vanish hd (le_of_not_gt h)]
    exact ⟨trivial,0,by decide,rfl⟩

end GraphCounts.BitLayer.Excess
