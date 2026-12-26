import GraphCounts.MaskedDecode

/-! For every column the lower certificate supplies a valuation
bound and the upper certificate controls each summand. A separate
cardinality bound can replace the factorial estimate. -/
namespace GraphCounts.BitLayer.Extremal
open Triangle
open Taper (col)

abbrev Table := ℕ → ℕ → ℕ

def trim (z H : Table) : Mask :=
  fun d i h => if z d (i+1) ≤ h ∧ h < H d (i+1) then none else some (fun _ => 0)

def Needed (z H : Table) (n N : ℕ) :=
  ∃ d ≤ n, ∃ i < d, ∃ h, active d i h ∧ z d (i+1) ≤ h ∧ h < H d (i+1) ∧ N = sample d i h

def Covers (z H : Table) (n : ℕ) :=
  ∀ d ≤ n, ∀ k, 0 < k → k ≤ d →
    2^(z d k) ∣ Short.reduced d (d+k) ∧ Short.reduced d (d+k) < 2^(H d k)

theorem needed_lt {z H : Table} {n N : ℕ} (h : Needed z H n N) :
    N < baseOrder (n+1) := by
  obtain ⟨d,a,i,b,h,r,_,_,rfl⟩ := h
  exact (interval b r.2).2.trans_le (Triangle.base_mono.monotone (Nat.succ_le_succ a))

theorem recover {z H : Table} {n : ℕ} {o : ℕ → ℕ}
    (u : Covers z H n) (g : ∀ N, Needed z H n N → o N = Triangle.query N) :
    decode (trim z H) o n = a n := by
  apply decode_ok
  intro d a i b h r
  obtain ⟨l,t⟩ := u d a (i+1) (Nat.succ_pos _) b
  rw [trim]
  by_cases e : z d (i+1) ≤ h ∧ h < H d (i+1)
  · rw [if_pos e]
    have m := g (sample d i h) ⟨d,a,i,b,h,r,e.1,e.2,rfl⟩
    exact m.trans (graph_agrees d i b h r)
  · rw [if_neg e]
    change 0 = bit (graphRow d i) h
    rw [graphRow,col,show d+1+i = d+(i+1) by omega]
    by_cases j : h < z d (i+1)
    · have q := dvd_trans (Nat.pow_dvd_pow 2 (show h+1 ≤ z d (i+1) from j)) l
      rw [← low_bit _ (Nat.lt_succ_self _),Nat.mod_eq_zero_of_dvd q]
      simp [bit]
    · have q : H d (i+1) ≤ h := by omega
      rw [bit,Nat.div_eq_of_lt (t.trans_le (Nat.pow_le_pow_right (by decide) q))]

theorem certified {z H : Table} {n : ℕ} {o : ℕ → ℕ}
    (v : ∀ d ≤ n, ∀ k, 0 < k → k ≤ d →
      ∃ c : Dual d, c.certifies k (z d k) ∧
      ∃ t, Upper d k (2*(k.choose 2 + t + 1)) ∧ (family d k).card * 2^t < 2^(H d k))
    (g : ∀ N, Needed z H n N → o N = Triangle.query N) :
    decode (trim z H) o n = a n := by
  refine recover ?_ g
  intro d a k p b
  obtain ⟨c,r,t,j,m⟩ := v d a k p b
  exact ⟨c.divides r,(family_bound j p).trans_lt m⟩

theorem factorial_recovery {z t : Table} {n : ℕ} {o : ℕ → ℕ}
    (v : ∀ d ≤ n, ∀ k, 0 < k → k ≤ d →
      ∃ c : Dual d, c.certifies k (z d k) ∧ Upper d k (2*(k.choose 2 + t d k + 1)))
    (g : ∀ N, Needed z (fun d k => 1+d.size*(d+k)+t d k) n N → o N = Triangle.query N) :
    decode (trim z (fun d k => 1+d.size*(d+k)+t d k)) o n = a n := by
  refine recover ?_ g
  intro d a k p b
  obtain ⟨c,r,u⟩ := v d a k p b
  exact window r u p b

end GraphCounts.BitLayer.Extremal
