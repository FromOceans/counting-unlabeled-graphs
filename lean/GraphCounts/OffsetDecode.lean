import GraphCounts.ExcessTail

/-! Recover a coefficient known to lie in [K,K+2^H) from its residue
modulo 2^H. The oracle still supplies bits of the original graph sum. -/
namespace GraphCounts.BitLayer.Excess
open Extremal (Table Mask Needed)

def liftDigit (K h x : ℕ) := bit (K + minus (2^h) x K) h

theorem lift_ok {K h R : ℕ} (b : R < 2^h) :
    liftDigit K h ((K+R) % 2^h) = bit (K+R) h := by
  have t : (K+R) % 2^h ≡ K+R [MOD 2^h] := Nat.mod_modEq _ _
  rw [liftDigit,minus_ok (Nat.two_pow_pos _) t,Nat.mod_eq_of_lt b]

def offsetMask (K H : Table) : Mask :=
  fun d i h => if h < Extremal.minExponent d (i+1) then some (fun _ => 0)
    else if h < H d (i+1) then none else some (liftDigit (K d (i+1)) h)

theorem offset_matches {K H : Table} {n : ℕ} {o : ℕ → ℕ}
    (v : ∀ d ≤ n, ∀ k, 0 < k → k ≤ d →
      ∃ R < 2^(H d k), Short.reduced d (d+k) = K d k + R)
    (g : ∀ N, Needed Extremal.minExponent H n N → o N = Triangle.query N) :
    ∀ d ≤ n, Extremal.Matches (offsetMask K H) d (Triangle.graphRow d) o := by
  intro d a i b h t
  have e : Triangle.graphRow d i = Short.reduced d (d+(i+1)) := by
    rw [Triangle.graphRow,Taper.col,show d+1+i = d+(i+1) by omega]
  rw [offsetMask]
  by_cases l : h < Extremal.minExponent d (i+1)
  · rw [if_pos l]
    change 0 = bit (Triangle.graphRow d i) h
    have p := dvd_trans (Nat.pow_dvd_pow 2 l) (Extremal.lower_ok d (i+1))
    rw [e,← low_bit _ (Nat.lt_succ_self _),Nat.mod_eq_zero_of_dvd p]
    simp [bit]
  rw [if_neg l]
  by_cases u : h < H d (i+1)
  · rw [if_pos u]
    have m := g (Triangle.sample d i h) ⟨d,a,i,b,h,t,le_of_not_gt l,u,rfl⟩
    exact m.trans (Triangle.graph_agrees d i b h t)
  · rw [if_neg u]
    change liftDigit _ _ (Triangle.graphRow d i % 2^h) = bit _ h
    obtain ⟨R,r,j⟩ := v d a (i+1) (Nat.succ_pos _) b
    rw [e,j]
    exact lift_ok (r.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt u)))

theorem offset_recovery {K H : Table} {n : ℕ} {o : ℕ → ℕ}
    (v : ∀ d ≤ n, ∀ k, 0 < k → k ≤ d →
      ∃ R < 2^(H d k), Short.reduced d (d+k) = K d k + R)
    (g : ∀ N, Needed Extremal.minExponent H n N → o N = Triangle.query N) :
    Extremal.decode (offsetMask K H) o n = a n :=
  Extremal.decode_ok _ (offset_matches v g)

def cutoff (B d k : ℕ) :=
  min (Extremal.maxExponent d k) (threshold k (d-k) B)

def heightAt (B : ℕ → ℕ) (d k : ℕ) :=
  (Extremal.familySize d k).size + cutoff (B d) d k

theorem no_more (B : ℕ → ℕ) (d k : ℕ) : heightAt B d k ≤ Extremal.cap d k := by
  unfold heightAt cutoff Extremal.cap
  omega

theorem high_zero {d k : ℕ} (a : 0 < k) : high d k (Extremal.maxExponent d k) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨L,u,l,s,e⟩ := full_list hp
  have t := (Extremal.pair_certificate d k).energy_lt a u s l
  rw [exponent,e,if_neg (by omega)]

theorem offset_exact {K : Table} {B : ℕ → ℕ} {n : ℕ} {o : ℕ → ℕ}
    (v : ∀ d ≤ n, ∀ k, 0 < k → k ≤ d → K d k = high d k (cutoff (B d) d k))
    (g : ∀ N, Needed Extremal.minExponent (heightAt B) n N → o N = Triangle.query N) :
    Extremal.decode (offsetMask K (heightAt B)) o n = a n := by
  refine offset_recovery ?_ g
  intro d a k p b
  rw [v d a k p b]
  exact split_at _ _ _

end GraphCounts.BitLayer.Excess
