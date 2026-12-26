import GraphCounts.SparseImage

namespace GraphCounts.BitLayer.Sparse
variable {t : ℕ}

theorem two_values {x : RingAt t} (h : x+x = 0) :
    x.val = 0 ∨ x.val+x.val = 2^t := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_add,ZMod.val_zero] at e
  have lt := ZMod.val_lt x
  by_cases u : x.val+x.val < 2^t
  · rw [Nat.mod_eq_of_lt u] at e
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem two_bound (I : Type) [Finite I] (t : ℕ) :
    Nat.card (twice (I → RingAt t)).ker ≤ 2^Nat.card I := by
  let m : (twice (I → RingAt t)).ker → (I → Bool) :=
    fun x i => decide ((x.val i).val = 0)
  have e : Function.Injective m := by
    intro x y h
    apply Subtype.ext
    funext i
    have u := two_values (x := x.val i) (congrFun (AddMonoidHom.mem_ker.mp x.property) i)
    have v := two_values (x := y.val i) (congrFun (AddMonoidHom.mem_ker.mp y.property) i)
    have a := congrFun h i
    simp only [m,decide_eq_decide] at a
    exact ZMod.val_injective _ (by omega)
  have k := Nat.card_le_card_of_injective m e
  rwa [Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at k

theorem log_power (n k : ℕ) (h : 0 < n) :
    Nat.log 2 (n * 2^k) = Nat.log 2 n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih,add_assoc]

noncomputable def sizeLog {G : Type} [AddCommGroup G] (L : AddSubgroup G) := Nat.log 2 (Nat.card L)

theorem rank_bound {G I : Type} [AddCommGroup G] [Finite G] [Finite I]
    {L K : AddSubgroup G} (f : G →+ (I → RingAt t))
    (h : L ⊓ f.ker ≤ K) (d : ∀ x ∈ L, x+x ∈ K) :
    sizeLog L - sizeLog K ≤ Nat.card I := by
  have e := (doubling_bound f h d).trans (Nat.mul_le_mul_left _ (two_bound I t))
  have le := Nat.log_mono_right (b := 2) e
  rw [log_power _ _ Nat.card_pos] at le
  unfold sizeLog
  omega

end GraphCounts.BitLayer.Sparse
