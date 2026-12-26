import GraphCounts.LowTerms
import GraphCounts.OffsetAlgorithm

/-! Both ends of a coefficient can now be predicted by enumerating
the same restricted list family. Only the middle interval is sampled. -/
namespace GraphCounts.BitLayer.Excess
open Extremal (minExponent Needed cached makeTable Table)

def startAt (B : ℕ → ℕ) (d k : ℕ) := max (minExponent d k) (lowCut d k (B d))

def lowValue (B : ℕ → ℕ) (d k : ℕ) :=
  if minExponent d k < lowCut d k (B d) then lowSum d k (B d) else 0

theorem first_bits {d k h : ℕ} (B : ℕ → ℕ) (b : k ≤ d) (l : h < startAt B d k) :
    bit (lowValue B d k) h = bit (Short.reduced d (d+k)) h := by
  unfold startAt at l
  rw [lowValue]
  split
  · exact low_digit _ b (by omega)
  · have e := dvd_trans (Nat.pow_dvd_pow 2 (show h+1 ≤ minExponent d k by omega))
      (Extremal.lower_ok d k)
    rw [← low_bit (Short.reduced d (d+k)) (Nat.lt_succ_self h),Nat.mod_eq_zero_of_dvd e]

def twoMask (K H Z V : Table) : Extremal.Mask :=
  fun d i h => if h < Z d (i+1) then some (fun _ => bit (V d (i+1)) h)
    else if h < H d (i+1) then none else some (liftDigit (K d (i+1)) h)

def both (B : ℕ → ℕ) (n : ℕ) (o : ℕ → ℕ) :=
  let K := makeTable n (offset B)
  let H := makeTable n (heightAt B)
  let Z := makeTable n (startAt B)
  let V := makeTable n (lowValue B)
  Extremal.decode (twoMask (cached K) (cached H) (cached Z) (cached V)) o n

theorem both_ok (B : ℕ → ℕ) {n : ℕ} {o : ℕ → ℕ}
    (g : ∀ N, Needed (startAt B) (heightAt B) n N → o N = Triangle.query N) :
    both B n o = a n := by
  apply Extremal.decode_ok
  intro d a i b h t
  have e : Triangle.graphRow d i = Short.reduced d (d+(i+1)) := by
    rw [Triangle.graphRow,Taper.col,show d+1+i = d+(i+1) by omega]
  rw [twoMask,Extremal.cached_eq _ a b,Extremal.cached_eq _ a b,
    Extremal.cached_eq _ a b,Extremal.cached_eq _ a b]
  by_cases l : h < startAt B d (i+1)
  · rw [if_pos l]
    change bit (lowValue B d (i+1)) h = bit (Triangle.graphRow d i) h
    rw [e,first_bits B b l]
  rw [if_neg l]
  by_cases u : h < heightAt B d (i+1)
  · rw [if_pos u]
    exact (g _ ⟨d,a,i,b,h,t,le_of_not_gt l,u,rfl⟩).trans (Triangle.graph_agrees d i b h t)
  · rw [if_neg u]
    change liftDigit _ _ (Triangle.graphRow d i % 2^h) = bit _ h
    obtain ⟨R,r,j⟩ := split_at d (i+1) (cutoff (B d) d (i+1))
    rw [e,offset_ok B d (i+1) (Nat.succ_pos _) b,j]
    exact lift_ok (r.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt u)))

theorem middle_subset {n N : ℕ} (B : ℕ → ℕ)
    (h : Needed (startAt B) (heightAt B) n N) : Needed minExponent (heightAt B) n N := by
  obtain ⟨d,a,i,b,j,u,v,t,e⟩ := h
  exact ⟨d,a,i,b,j,u,(le_max_left _ _).trans v,t,e⟩

theorem from_prefix (n : ℕ) (v : Fin (Triangle.baseOrder (n+1)) → Bool)
    (g : ∀ i, Needed (startAt budget) (heightAt budget) n i.val →
      (v i).toNat = Triangle.query i.val) :
    both budget n (fun N => if h : N < Triangle.baseOrder (n+1) then
      (v ⟨N,h⟩).toNat else 0) = a n := by
  apply both_ok
  intro N h
  rw [dif_pos (Extremal.needed_lt h)]
  exact g _ h

end GraphCounts.BitLayer.Excess
