import GraphCounts.SparseEndpoints

namespace GraphCounts.BitLayer.Sparse
variable (B : ℕ → ℕ)

def layerAt (B : ℕ → ℕ) (d start : ℕ) :=
  (endpoints B d).layout d start ((endpoints B d).top (2*d))

def origin (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 64
  | d+1 => max (64*(d+2)^2) (layerAt B d (origin B d)).stop

def layer (B : ℕ → ℕ) (d : ℕ) := layerAt B d (origin B d)

theorem layer_valid (d : ℕ) :
    (endpoints B d).Valid d (origin B d) ((endpoints B d).top (2*d)) (layer B d) :=
  Frame.layout_valid _ _ _ _

theorem origin_min (d : ℕ) : 64*(d+1)^2 ≤ origin B d := by
  cases d with
  | zero => rw [origin]; decide
  | succ d => rw [origin]; exact le_max_left _ _

theorem end_le (d : ℕ) : (layer B d).stop ≤ origin B (d+1) := by
  rw [origin]
  exact le_max_right _ _

theorem origin_mono : Monotone (origin B) :=
  monotone_nat_of_le_succ fun d => (layer_valid B d).lower.trans (end_le B d)

theorem layer_width (d : ℕ) :
    (layer B d).stop ≤ origin B d + 5*d^2*(2*d+1) := by
  apply (layer_valid B d).upper.trans
  by_cases hd : 1 ≤ d
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (top_bound B hd)) _
  have e : d = 0 := by omega
  subst d
  have a : (endpoints B 0).top 0 = 0 := by
    simp [endpoints,Frame.top,extendColumn]
  rw [a]
  simp

theorem order_bound (d : ℕ) : (layer B d).stop ≤ 64*(d+1)^4 := by
  induction d with
  | zero =>
    apply (layer_width _ _).trans
    rw [origin]
    decide
  | succ d ih =>
    apply (layer_width _ _).trans
    rw [origin,← show layer B d = layerAt B d (origin B d) from rfl,← max_add_add_right]
    apply max_le
    · nlinarith [Nat.zero_le (d^4),Nat.zero_le (d^3),Nat.zero_le (d^2)]
    · nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^2)]

theorem isolation {d : ℕ} (hd : 1 ≤ d) :
    (layer B d).stop ≤ 2^(5*(d+1)) := by
  have e := (order_bound B d).trans (Nat.mul_le_mul_left 64
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)) 4))
  change (layer B d).stop ≤ 2^6*(2^d)^4 at e
  rw [← pow_mul,← pow_add] at e
  exact e.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem layer_recovered {d : ℕ} {r : ℕ → ℕ} (hd : 1 ≤ d)
    (h : (layer B d).plan.Replies r) :
    ∀ k ≤ 2*d, (layer B d).output r k = Short.reduced d k := by
  have e : skip d + (endpoints B d).top (2*d) ≤ origin B d := by
    apply le_trans _ (origin_min B d)
    unfold skip
    nlinarith [top_bound B hd,two_choose (d+1)]
  exact Frame.layer_ok hd (origin_min B d) (isolation B hd) e (endpoints_ok B hd) h

end GraphCounts.BitLayer.Sparse
