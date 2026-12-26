import GraphCounts.HighTerms

/-! Enumerate only the short descriptions. The computed offset can
contribute carries at any height. Materialize it before the digit sweep. -/
namespace GraphCounts.BitLayer.Excess
open Extremal (familySize minExponent maxExponent cached makeTable Needed)

def offset (B : ℕ → ℕ) (d k : ℕ) :=
  if threshold k (d-k) (B d) < maxExponent d k then
    shortSum d k (threshold k (d-k) (B d)) (B d)
  else 0

theorem offset_ok (B : ℕ → ℕ) (d k : ℕ) (a : 0 < k) (b : k ≤ d) :
    offset B d k = high d k (cutoff (B d) d k) := by
  rw [offset,cutoff]
  by_cases e : threshold k (d-k) (B d) < maxExponent d k
  · rw [if_pos e,min_eq_right e.le,short_sum_ok b]
  · rw [if_neg e,min_eq_left (le_of_not_gt e),high_zero a]

def cachedMask (K H Z : Extremal.Table) : Extremal.Mask :=
  fun d i h => if h < Z d (i+1) then some (fun _ => 0)
    else if h < H d (i+1) then none else some (liftDigit (K d (i+1)) h)

def run (B : ℕ → ℕ) (n : ℕ) (o : ℕ → ℕ) :=
  Extremal.decode (cachedMask (cached (makeTable n (offset B)))
    (cached (makeTable n (heightAt B))) (cached (makeTable n minExponent))) o n

theorem recovery (B : ℕ → ℕ) {n : ℕ} {o : ℕ → ℕ}
    (g : ∀ N, Needed minExponent (heightAt B) n N → o N = Triangle.query N) :
    run B n o = a n := by
  have v (d : ℕ) (_ : d ≤ n) (k : ℕ) (p : 0 < k) (b : k ≤ d) :
      ∃ R < 2^heightAt B d k, Short.reduced d (d+k) = offset B d k + R := by
    rw [offset_ok B d k p b]
    exact split_at _ _ _
  apply Extremal.decode_ok
  intro d a i b h t
  rw [cachedMask,Extremal.cached_eq _ a b,Extremal.cached_eq _ a b,Extremal.cached_eq _ a b]
  exact offset_matches v g d a i b h t

def budget (d : ℕ) := d.size^2

theorem fewer {n N : ℕ} (B : ℕ → ℕ)
    (h : Needed minExponent (heightAt B) n N) : Needed minExponent Extremal.cap n N := by
  obtain ⟨d,a,i,b,j,u,v,t,e⟩ := h
  exact ⟨d,a,i,b,j,u,v,t.trans_le (no_more B d (i+1)),e⟩

end GraphCounts.BitLayer.Excess
