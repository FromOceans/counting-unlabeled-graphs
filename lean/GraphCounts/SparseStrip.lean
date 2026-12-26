import GraphCounts.SparsePascal

namespace GraphCounts.BitLayer.Sparse
variable {I : Type} [DecidableEq I] {D t : ℕ} {is : List I}

def rows (D t start i : ℕ) := pascal D t (start+i)

theorem full_depth {y : Vec D t} (h : deep t y) : y = 0 := by
  funext i
  exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt (h i) (ZMod.val_lt _))

variable (all : ∀ i, i ∈ is) (g : I → Vec D t) (start : ℕ)
include all

theorem progress {a b k : ℕ} (ht : b+k ≤ t)
    (h : ∀ y ∈ span (basis is g (rows D t start) a), deep b y) :
    ∀ y ∈ span (basis is g (rows D t start) (a+k*(D+1))), deep (b+k) y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    let v := a+k*(D+1)
    have q := ih (by omega)
    rw [Nat.succ_mul,← add_assoc,← add_assoc]
    intro y hy
    apply pascal_deep (x := start+v) (by omega)
    intro j hj
    rw [add_assoc]
    apply block (b := b+k) g (rows D t start) all (a := v) (n := v+(D+1)) _ (v+j)
      (by omega) (by omega) y hy
    intro i _ _ w hw
    exact eval_deep _ (by omega) (q _ hw)

theorem complete (n : ℕ) (hn : t*(D+1) ≤ n) :
    span (basis is g (rows D t start) n) = ⊥ := by
  have u := progress all g start (a := 0) (b := 0) (k := t) (by omega)
    (by intro y _ i; simp)
  rw [zero_add,zero_add] at u
  apply le_bot_iff.mp
  intro y hy
  exact AddSubgroup.mem_bot.mpr (full_depth (u y (nested _ _ _ hn hy)))

theorem strip_cost {q : ℕ} (hq : Nat.card (span g) = 2^q) (n : ℕ) (hn : t*(D+1) ≤ n) :
    reads is g (rows D t start) n = q := by
  have e := scan_card g (rows D t start) all n
  rw [hq,complete all g start n hn,AddSubgroup.card_bot,one_mul] at e
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) e.symm

theorem strip_ok (z : ℕ → RingAt t) {x y : Vec D t} (h : y-x ∈ span g)
    (n : ℕ) (hn : t*(D+1) ≤ n) (r : ℕ → Fin t → ℕ)
    (hr : ∀ i < n, ∀ j, request is g (rows D t start) i = some j →
      r i j = bit (rows D t start i y + z i).val j.val) :
    decode is g (rows D t start) z x r n = y := by
  rw [depends is g (rows D t start) z x r _ n hr]
  have e := scan_ok g (rows D t start) all z h n
  rw [complete all g start n hn,AddSubgroup.mem_bot,sub_eq_zero] at e
  exact e.symm

end GraphCounts.BitLayer.Sparse
