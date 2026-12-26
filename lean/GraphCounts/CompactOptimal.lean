import GraphCounts.CompactBudget

/-! Recover successive rectangles and match the independent-column
information bound with a nearly consecutive set of orders. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle

def liftRow (d : ℕ) (x : ℕ → ℕ) (i : ℕ) := 2^pad d * x i

def Bounded (d : ℕ) (x : ℕ → ℕ) :=
  ∀ i < d, 2^(zeros d i+pad d) ∣ x i ∧ x i < 2^(top d i+pad d)

variable {d h i m : ℕ} {R : Block} {x y : ℕ → ℕ}

theorem bounded (a : Fits d x) : Bounded d (liftRow d x) := by
  intro j hj
  obtain ⟨b,c⟩ := a j hj
  rw [liftRow,add_comm _ (pad d),add_comm _ (pad d),pow_add,pow_add]
  exact ⟨Nat.mul_dvd_mul_left _ b,Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos _)⟩

theorem exact_left (a : Bounded d x) (b : Bounded d y) (l : Flat d (h+pad d) x y)
    (k : i < d) (r : top d i ≤ h) : x i = y i := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right r (pad d))
  have e : x i % 2^(h+pad d) = y i % 2^(h+pad d) := l i k
  rwa [Nat.mod_eq_of_lt ((a i k).2.trans_le t),Nat.mod_eq_of_lt ((b i k).2.trans_le t)] at e

theorem Placed.ends (r : Placed R) (a : Bounded R.d x) (b : Bounded R.d y)
    (l : Flat R.d (R.u+pad R.d) x y) : R.Ends x y := by
  constructor
  · exact fun i hi => exact_left a b l (hi.trans_le ((Nat.le_add_right _ _).trans R.fit)) (r.left hi)
  · intro i hi v
    have z := Nat.pow_dvd_pow 2 (Nat.add_le_add_right (r.right hi v) (pad R.d))
    exact ⟨dvd_trans z (a i v).1,dvd_trans z (b i v).1⟩

theorem reconstruct_via (a : Bounded d x) (b : Bounded d y)
    (o : ∀ R : Block, Placed R → R.d = d → R.Ends x y →
      Flat d (R.u+pad d) x y → Flat d (R.v+pad d) x y) :
    ∀ h, Flat d (h+pad d) x y := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro i hi
    by_cases e : h ≤ zeros d i
    · have z := Nat.pow_dvd_pow 2 (Nat.add_le_add_right e (pad d))
      exact (Nat.mod_eq_zero_of_dvd (dvd_trans z (a i hi).1)).trans
        (Nat.mod_eq_zero_of_dvd (dvd_trans z (b i hi).1)).symm
    have f := ih (h-1) (by omega)
    by_cases s : top d i ≤ h-1
    · rw [exact_left a b f hi s]
    have g : active d i (h-1) := ⟨by omega,by omega⟩
    let B := run hi g
    obtain ⟨r,c⟩ := runs hi g
    have u : B.u ≤ h-1 := c.2.2.1
    have v : h-1 < B.v := c.2.2.2
    have t := ih B.u (by omega)
    have w := o B r rfl (r.ends a b t) t i hi
    exact w.of_dvd (Nat.pow_dvd_pow _ (Nat.add_le_add_right (show h ≤ B.v by omega) (pad d)))

theorem reconstruct (a : Bounded d x) (b : Bounded d y)
    (o : ∀ R : Block, Placed R → R.d = d → R.observations x y) :
    ∀ h, Flat d (h+pad d) x y := by
  apply reconstruct_via a b
  intro B r e z v
  subst d
  exact B.recover z v (o B r rfl)

theorem row_eq (a : Fits d x) (b : Fits d y)
    (o : ∀ R : Block, Placed R → R.d = d → R.observations (liftRow d x) (liftRow d y))
    (i : ℕ) (hi : i < d) : x i = y i := by
  have l := reconstruct (bounded a) (bounded b) o (top d i)
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (exact_left (bounded a) (bounded b) l hi le_rfl)

def observe (x : Family m) (q : Ticket m) : Bool :=
  decide (bit (evaluate q.1.val (address q) (liftRow q.1.val (unpack (x q.1)))) (position q) = 1)

theorem Placed.canonical (r : Placed R) (a : R.covers i h) :
    run (a.2.1.trans_le R.fit) (r.live a) = R := by
  obtain ⟨s,b⟩ := runs (a.2.1.trans_le R.fit) (r.live a)
  apply s.unique r rfl
  have k := a.2.2
  have l := b.2.2
  rcases lt_trichotomy (run (a.2.1.trans_le R.fit) (r.live a)).u R.u with z|z|z
  · have := s.gap _ r.lo z; omega
  · exact z
  · have := r.gap _ s.lo z; omega

theorem observe_inj (m : ℕ) : Function.Injective (observe (m := m)) := by
  intro x y e
  funext d
  apply unpack_inj
  apply row_eq (fits_unpack _) (fits_unpack _)
  intro R r v i h c
  have z := r.live c
  have b : i < d.val := (c.2.1.trans_le R.fit).trans_eq v
  have g : active d.val i h := v ▸ z
  have u : h-zeros d.val i < width d.val i := by unfold width; unfold active at g; omega
  let q : Ticket m := ⟨d,⟨i,b⟩,⟨_,u⟩⟩
  have f : Triangle.level q = h := Nat.add_sub_of_le g.1
  have p : blockOf q = R := by
    have t : ∀ (n j k : ℕ) (l : j < n) (w : active n j k),
        n = R.d → j = i → k = h → run l w = R := by
      rintro _ _ _ l w rfl rfl rfl
      exact r.canonical c
    exact t _ _ _ q.2.1.isLt (valid q) v.symm rfl f
  have l := congrFun e q
  simp only [observe,address,position,p,f,decide_eq_decide] at l
  change (bit (evaluate d.val (R.order i h) (liftRow d.val (unpack (x d)))) (R.height i h) = 1 ↔
    bit (evaluate d.val (R.order i h) (liftRow d.val (unpack (y d)))) (R.height i h) = 1) at l
  unfold Same
  rw [v]
  unfold bit at l ⊢
  omega

theorem optimal (m : ℕ) :
    Function.Injective (address (m := m)) ∧ Function.Injective (observe (m := m)) ∧
    (∀ q : Ticket m, address q < total m + 64*(m+1)^2 + 16*((2*m).size+1)*m^3) ∧
    ∀ q, ∀ f : Family m → Fin q → Bool, Function.Injective f → Fintype.card (Ticket m) ≤ q := by
  refine ⟨address_inj m,observe_inj m,fun q => (address_lt q).trans_le (cost m),?_⟩
  rw [ticket_card]
  exact fun _ => lower

end GraphCounts.BitLayer.Compact
