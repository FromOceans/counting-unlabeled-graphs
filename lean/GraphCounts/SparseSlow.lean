import GraphCounts.SparseRecurrence

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t b w : ℕ} {r : ℝ}

theorem log_gap {G : Type} [AddCommGroup G] [Finite G] {K L : AddSubgroup G}
    (le : K ≤ L) {v : G} (hv : v ∈ L) (ne : v ∉ K) :
    sizeLog K + 1 ≤ sizeLog L := by
  let m : K × Bool → L := fun p =>
    ⟨p.1.val + if p.2 then v else 0,L.add_mem (le p.1.property)
      (by split; exact hv; exact L.zero_mem)⟩
  have e : Function.Injective m := by
    rintro ⟨x,a⟩ ⟨y,c⟩ h
    have k : x.val + (if a then v else 0) = y.val + (if c then v else 0) :=
      congrArg Subtype.val h
    have eq : a = c := by
      cases a <;> cases c <;> simp at k ⊢
      · exact ne (K.add_mem_cancel_left y.property |>.mp (k ▸ x.property))
      · exact ne (K.add_mem_cancel_left x.property |>.mp (k.symm ▸ y.property))
    subst c
    exact Prod.ext (Subtype.ext (add_right_cancel k)) rfl
  have u := Nat.log_mono_right (b := 2) (Nat.card_le_card_of_injective m e)
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.log_mul_base (by decide) Nat.card_pos.ne'] at u

theorem hit_depth {L : AddSubgroup (Vec D t)} (bt : b < t)
    {x : Vec D t} (hx : x ∈ L) (h : ¬ deep (b+1) x) :
    ∃ y ∈ L, deep b y ∧ ¬ deep (b+1) y := by
  induction b with
  | zero => exact ⟨x,hx,by intro i; simp,h⟩
  | succ b ih =>
    by_cases e : deep (b+1) x
    · exact ⟨x,hx,e,h⟩
    obtain ⟨y,hy,u,v⟩ := ih (by omega) e
    refine ⟨y+y,L.add_mem hy hy,deep_twice u,?_⟩
    intro a
    apply v
    intro i
    have k := a i
    rw [Pi.add_apply,ZMod.val_add,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 bt),
      ← mul_two,pow_succ (2:ℕ) (b+1),Nat.mul_dvd_mul_iff_right (by decide)] at k
    exact k

theorem rank_positive {L : AddSubgroup (Vec D t)} (bt : b < t)
    {x : Vec D t} (hx : x ∈ L) (h : ¬ deep (b+1) x) : 1 ≤ rankAt L b := by
  obtain ⟨y,hy,u,v⟩ := hit_depth bt hx h
  have e := log_gap (stage_le L (Nat.le_succ b)) (v := y) ⟨hy,u⟩ (fun he => v he.2)
  change sizeLog (stage L (b+1)) + 1 ≤ sizeLog (stage L b) at e
  unfold rankAt
  omega

theorem energy_floor {L : AddSubgroup (Vec D t)} (bt : b ≤ t) (hw : 1 ≤ w)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {x : Vec D t} (hx : x ∈ L) (h : ¬ deep b x) :
    r^b ≤ energy w r L := by
  have e (i : ℕ) (hi : i ∈ range t) :
      (if b ≤ i+0 then r^(i+0) else 0) ≤ (rankAt L i : ℝ) * r^i := by
    simp only [add_zero]
    split
    · next he =>
      have a := rank_positive (mem_range.mp hi) hx (fun k => h (less_deep k (by omega)))
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast a)
    · positivity
  have z := weight_tail r 0 b t
  rw [add_zero,max_eq_left (Nat.zero_le _),min_eq_right bt] at z
  rw [← z,energy]
  exact add_le_add (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hw))
    (mul_le_mul_of_nonneg_left (sum_le_sum e) (sub_nonneg.mpr hr'))

end GraphCounts.BitLayer.Sparse
