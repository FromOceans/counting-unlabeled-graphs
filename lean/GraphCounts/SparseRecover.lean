import GraphCounts.SparseCarry

namespace GraphCounts.BitLayer.Sparse
variable {D : ℕ}

def ask (z : Fin (D+1) → ℕ) (t start i : ℕ) : Option (Fin t) :=
  request (List.finRange (D+1)) (diagonal t z) (rows D t start) i

def restore (z : Fin (D+1) → ℕ) (u t start : ℕ) (x r : ℕ → ℕ) (k : Fin (D+1)) : ℕ :=
  let y := decode (List.finRange (D+1)) (diagonal t z) (rows D t start)
    (carry D t u start x) (digits D t u x) (fun i _ => r i) (t*(D+1))
  x k.val % 2^u + 2^u * (y k).val

theorem restore_ok {z : Fin (D+1) → ℕ} {u t start : ℕ} {x c r : ℕ → ℕ}
    (hz : ∀ k, z k ≤ t)
    (h : ∀ k : Fin (D+1), x k.val % 2^(u+z k) = c k.val % 2^(u+z k))
    (hr : ∀ i < t*(D+1), ∀ j, ask z t start i = some j →
      r i = bit (binEval c D (start+i)) (u+j.val)) (k : Fin (D+1)) :
    restore z u t start x r k = c k.val % 2^(u+t) := by
  have lo (i : ℕ) (hi : i ≤ D) : x i % 2^u = c i % 2^u := by
    have e := congrArg (fun a => a % 2^u) (h ⟨i,Nat.lt_succ_of_le hi⟩)
    simpa only [pow_add,Nat.mod_mul_right_mod] using e
  have e := strip_ok List.mem_finRange _ start (carry D t u start x) (initial z hz h)
    _ le_rfl (fun i _ => r i) (by
      intro i hi j a
      exact (hr i hi j a).trans (carry_ok start i j lo).symm)
  simp only [restore]
  rw [e,lo _ (Nat.le_of_lt_succ k.isLt),digits,ZMod.val_natCast,pow_add,Nat.mod_mul]

theorem isolated {d N h : ℕ} (hd : 1 ≤ d) (hl : 64*(d+1)^2 ≤ N)
    (hu : N+1 ≤ 2^(5*(d+1))) (hh : skip d + h < N) :
    bit (N.factorial * GraphCounts.a N) (cut N d + (skip d + h)) =
      bit (binEval (Short.reduced d) (2*d) N) h := by
  have r := low_bit (N.factorial * GraphCounts.a N / 2^cut N d) hh
  rw [sample_wide hd hl hu,← Short.eval_eq] at r
  unfold bit at r ⊢
  rw [pow_add (2 : ℕ) (skip d) h,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.div_div_eq_div_mul,← pow_add,← pow_add] at r
  exact r.symm

theorem graph_strip {d u t start : ℕ} {z : Fin (2*d+1) → ℕ} {x r : ℕ → ℕ}
    (hd : 1 ≤ d) (hl : 64*(d+1)^2 ≤ start)
    (hu : start+t*(2*d+1) ≤ 2^(5*(d+1))) (hh : skip d + (u+t) ≤ start)
    (hz : ∀ k, z k ≤ t) (h : ∀ k : Fin (2*d+1),
      x k.val % 2^(u+z k) = Short.reduced d k.val % 2^(u+z k))
    (hr : ∀ i < t*(2*d+1), ∀ j, ask z t start i = some j →
      r i = bit ((start+i).factorial * GraphCounts.a (start+i))
        (cut (start+i) d + (skip d + (u+j.val)))) (k : Fin (2*d+1)) :
    restore z u t start x r k = Short.reduced d k.val % 2^(u+t) := by
  apply restore_ok hz h _ k
  intro i hi j a
  exact (hr i hi j a).trans (isolated hd (by omega) (by omega) (by omega))

end GraphCounts.BitLayer.Sparse
