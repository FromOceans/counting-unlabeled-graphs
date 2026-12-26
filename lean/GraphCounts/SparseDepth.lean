import GraphCounts.SparseRank

namespace GraphCounts.BitLayer.Sparse
variable {D t b a : ℕ} {x y : Vec D t}

theorem less_deep (h : deep b x) (e : a ≤ b) : deep a x :=
  fun i => (Nat.pow_dvd_pow 2 e).trans (h i)

theorem deep_zero (b : ℕ) : deep b (0 : Vec D t) := by
  intro i
  simp

theorem deep_add (h : deep b x) (k : deep b y) : deep b (x+y) := by
  by_cases bt : b ≤ t
  · intro i
    rw [Pi.add_apply,ZMod.val_add,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 bt)]
    exact Nat.dvd_add (h i) (k i)
  rw [full_depth (less_deep h (le_of_not_ge bt)),zero_add]
  exact k

theorem deep_neg (h : deep b x) : deep b (-x) := by
  by_cases bt : b ≤ t
  · intro i
    rw [← project_zero (fun _ => b) i bt,map_neg,neg_eq_zero,project_zero]
    exact h i
  rw [full_depth (less_deep h (le_of_not_ge bt)),neg_zero]
  exact deep_zero b

theorem deep_twice (h : deep b x) : deep (b+1) (x+x) := by
  by_cases bt : b < t
  · intro i
    rw [Pi.add_apply,ZMod.val_add,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 bt),← mul_two,pow_succ]
    exact Nat.mul_dvd_mul (h i) (dvd_refl 2)
  rw [full_depth (less_deep h (le_of_not_gt bt)),zero_add]
  exact deep_zero _

def stage (L : AddSubgroup (Vec D t)) (b : ℕ) : AddSubgroup (Vec D t) where
  carrier := {x | x ∈ L ∧ deep b x}
  zero_mem' := ⟨L.zero_mem,deep_zero _⟩
  add_mem' := fun h k => ⟨L.add_mem h.1 k.1,deep_add h.2 k.2⟩
  neg_mem' := fun h => ⟨L.neg_mem h.1,deep_neg h.2⟩

noncomputable def rankAt (L : AddSubgroup (Vec D t)) (b : ℕ) :=
  sizeLog (stage L b) - sizeLog (stage L (b+1))

theorem stage_zero (L : AddSubgroup (Vec D t)) : stage L 0 = L := by
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,by intro i; simp⟩⟩

theorem stage_last (L : AddSubgroup (Vec D t)) : stage L t = ⊥ := by
  apply le_bot_iff.mp
  exact fun x h => AddSubgroup.mem_bot.mpr (full_depth h.2)

theorem stage_le (L : AddSubgroup (Vec D t)) (h : a ≤ b) : stage L b ≤ stage L a :=
  fun _ hx => ⟨hx.1,less_deep hx.2 h⟩

theorem digit_bound {I : Type} [Finite I] {r : ℕ} (L : AddSubgroup (Vec D t))
    (f : Vec D t →+ (I → RingAt r))
    (h : ∀ x ∈ L, deep b x → f x = 0 → deep (b+1) x) :
    rankAt L b ≤ Nat.card I := by
  apply rank_bound f
  · exact fun x hx => ⟨hx.1.1,h x hx.1.1 hx.1.2 hx.2⟩
  · exact fun x hx => ⟨L.add_mem hx.1 hx.1,deep_twice hx.2⟩

end GraphCounts.BitLayer.Sparse
