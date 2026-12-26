import GraphCounts.SparseDecay

namespace GraphCounts.BitLayer.Sparse
open Finset

variable {D t B start : ℕ} {r : ℝ} {S : Finset (Fin (D+1))}

def mask (t : ℕ) (S : Finset (Fin (D+1))) (i : Fin (D+1)) :=
  if i ∈ S then 0 else t

theorem mask_le (t : ℕ) (S : Finset (Fin (D+1))) (i : Fin (D+1)) : mask t S i ≤ t := by
  unfold mask
  split <;> omega

theorem mask_size (t : ℕ) (S : Finset (Fin (D+1))) : budget t (mask t S) = t * S.card := by
  unfold budget
  have e (i : Fin (D+1)) : t-mask t S i = if i ∈ S then t else 0 := by
    unfold mask
    split <;> simp
  simp_rw [e]
  rw [← sum_filter,sum_const]
  simp [mul_comm]

theorem mask_support {x : Vec D t} (h : x ∈ span (diagonal t (mask t S))) : onSet S x := by
  intro i hi
  have e := diagonal_dvd _ (mask_le t S) h i
  rw [mask,if_neg hi] at e
  exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt e (ZMod.val_lt _))

def remain (S : Finset (Fin (D+1))) (t start n : ℕ) :=
  span (basis (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start) n)

theorem remain_support {n : ℕ} {x : Vec D t} (h : x ∈ remain S t start n) : onSet S x := by
  have le : remain S t start n ≤ remain S t start 0 :=
    nested _ _ _ (Nat.zero_le n)
  have e := le h
  rw [remain,basis] at e
  exact mask_support e

/-- Finite precision formulation of the inverse bound. -/
def Detects (S : Finset (Fin (D+1))) (t start B : ℕ) : Prop :=
  ∀ l < t, ∀ b, b+B < t → ∀ x : Vec D t, onSet S x →
    (∀ i : Fin S.card, 2^(b+B+1) ∣ (rows D t start (l*S.card+i.val) x).val) → deep (b+1) x

theorem rectangle_decay (inv : Detects S t start B) (hr : 0 < r) (hr' : r ≤ 1) :
    energy S.card r (remain S t start (t*S.card)) ≤
      (S.card:ℝ)/(rate B r)^t + S.card*r^t/r^B := by
  apply decay (fun i => energy S.card r (remain S t start (i*S.card))) hr hr'
  · exact energy_ceiling (supported_rank (fun _ hx => remain_support hx)) hr.le hr'
  intro i hi
  rw [Nat.succ_mul]
  apply recurrence List.mem_finRange _ _ _ hr.le hr'
  · intro j b hb x hx
    exact eval_deep _ hb hx
  · exact supported_rank (S := S) (fun _ hx => remain_support hx)
  · intro b hb x hx
    exact inv i hi b hb x (mask_support hx)

def window (S : Finset (Fin (D+1))) (t b : ℕ) := t*S.card + (t-b)*(D+1)

theorem rectangle_done (inv : Detects S t start B) (hw : 1 ≤ S.card)
    (hr : 0 < r) (hr' : r ≤ 1) {b : ℕ} (bt : b ≤ t)
    (cutoff : (S.card:ℝ)/(rate B r)^t + S.card*r^t/r^B < r^b) :
    remain S t start (window S t b) = ⊥ := by
  have h := potential_depth bt hw hr hr' (rectangle_decay inv hr hr') cutoff
  have v := progress List.mem_finRange (diagonal t (mask t S)) start
    (a := t*S.card) (k := t-b) (b := b) (by omega) h
  rw [Nat.add_sub_of_le bt] at v
  exact le_bot_iff.mp (fun y hy => AddSubgroup.mem_bot.mpr (full_depth (v y hy)))

theorem rectangle_cost {n : ℕ} (h : remain S t start n = ⊥) :
    reads (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start) n = t*S.card := by
  have e := scan_card (diagonal t (mask t S)) (rows D t start) List.mem_finRange n
  unfold remain at h
  rw [diagonal_card _ (mask_le t S),mask_size,h,AddSubgroup.card_bot,one_mul] at e
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) e.symm

end GraphCounts.BitLayer.Sparse
