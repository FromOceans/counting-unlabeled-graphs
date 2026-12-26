import GraphCounts.CompactOptimal

/-! One fixed bit of the scaled graph count at each physical order.
The selector does not depend on the reconstruction target. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle Finset

def index (N : ℕ) :=
  ∑ q : Ticket (N+1), if address q = N then
    cut N q.1.val + (skip q.1.val-pad q.1.val + position q) else 0

noncomputable def query (N : ℕ) := bit (N.factorial * GraphCounts.a N) (index N)

variable {R : Block} {d h i n m : ℕ}

theorem index_at (q : Ticket m) :
    index (address q) = cut (address q) q.1.val + (skip q.1.val-pad q.1.val+position q) := by
  have b : base q.1.val ≤ address q :=
    ((runs q.2.1.isLt (valid q)).1.limits (runs q.2.1.isLt (valid q)).2).1
  let k : Ticket (address q+1) :=
    ⟨⟨q.1.val,Nat.lt_succ_of_le ((base_mono.id_le _).trans b)⟩,q.2⟩
  have u : address k = address q := rfl
  rw [index,sum_eq_single k,if_pos u]
  · rfl
  · intro j _ ne
    exact if_neg (fun e => ne (address_inj _ (e.trans u.symm)))
  · simp

theorem Placed.bit_bound (r : Placed R) (b : R.covers i h) :
    skip R.d-pad R.d+R.height i h < R.order i h := by
  have l := (base_ge R.d).trans (r.limits b).1
  have g := (r.live b).2.trans_le (top_bound (b.2.1.trans_le R.fit))
  have p := pad_le R.d
  have u : R.order i h + 1 ≤ 2^(5*(R.d+1)) :=
    (r.limits b).2.trans_le (upper (by have := R.fit; have := R.pos; omega))
  have z : Factored.shift (R.order i h) (col R.d R.t) ≤ 5*(R.d+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Factored.shift_bound (by nlinarith) (by unfold col; have := R.fit; nlinarith)).trans
      (Nat.le_of_succ_le u)
  have v : R.height i h ≤ h+pad R.d+5*(R.d+1) := by
    unfold Block.height Block.skew
    split <;> omega
  unfold skip
  nlinarith only [l,g,p,v,two_choose (R.d+1),Nat.sub_le ((R.d+1).choose 2) (pad R.d),
    Nat.zero_le R.d,Nat.zero_le (R.d^2)]

theorem read (q : Ticket m) :
    query (address q) = bit (evaluate q.1.val (address q) (value q.1.val)) (position q) := by
  obtain ⟨r,b⟩ := runs q.2.1.isLt (valid q)
  have hd : 1 ≤ q.1.val := (Nat.succ_le_succ (Nat.zero_le _)).trans q.2.1.isLt
  have l : 64*(q.1.val+1)^2 ≤ address q := (base_ge _).trans (r.limits b).1
  have u : address q+1 ≤ 2^(5*(q.1.val+1)) := (r.limits b).2.trans_le (upper hd)
  have w : skip q.1.val-pad q.1.val+position q < address q := r.bit_bound b
  have e := low_bit ((address q).factorial * GraphCounts.a (address q) / 2^cut (address q) q.1.val) w
  rw [sample_wide hd l u,Taper.scale _ _ hd] at e
  rw [query,index_at]
  unfold bit at e ⊢
  rw [pow_add 2 (skip q.1.val-pad q.1.val),
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),Nat.div_div_eq_div_mul,← pow_add,← pow_add] at e
  exact e.symm

def required (n N : ℕ) := ∃ q : Ticket (n+1), N = address q

theorem count (n : ℕ) :
    (univ.image (address (m := n+1))).card = total (n+1) := by
  rw [card_image_of_injective _ (address_inj _),card_univ,ticket_card]

theorem ticket (r : Placed R) (c : R.covers i h) (a : R.d ≤ n) :
    ∃ q : Ticket (n+1), q.1.val = R.d ∧ address q = R.order i h ∧ position q = R.height i h := by
  have b := r.live c
  have u : h-zeros R.d i < width R.d i := by unfold width; unfold active at b; omega
  let q : Ticket (n+1) := ⟨⟨R.d,Nat.lt_succ_of_le a⟩,⟨i,c.2.1.trans_le R.fit⟩,⟨_,u⟩⟩
  have f : Triangle.level q = h := Nat.add_sub_of_le b.1
  have p : blockOf q = R := by
    have t : ∀ (k : ℕ) (w : active R.d i k), k = h → run (c.2.1.trans_le R.fit) w = R := by
      rintro _ w rfl
      exact r.canonical c
    exact t _ (valid q) f
  refine ⟨q,rfl,?_,?_⟩
  · rw [address,p,f]
  · rw [position,p,f]

theorem agree {o : ℕ → ℕ} (r : Placed R) (a : R.d ≤ n)
    (p : ∀ N, required n N → o N = query N) (c : R.covers i h) :
    o (R.order i h) = bit (evaluate R.d (R.order i h) (value R.d)) (R.height i h) := by
  obtain ⟨q,g,u,v⟩ := ticket r c a
  rw [p _ ⟨q,u.symm⟩,← u,read,g,v]

end GraphCounts.BitLayer.Compact
