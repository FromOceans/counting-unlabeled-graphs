import GraphCounts.Decode
import GraphCounts.Stable

/-! Lemma 4 on lists of cycle lengths. Equal lengths count with multiplicity. -/
namespace GraphCounts.Decode
open Finset

def energy : List ℕ → ℕ
  | [] => 0
  | x :: xs => energy xs + x/2 + F x xs

def G (L R : List ℕ) := (L.map (fun x => F x R)).sum
def oddCount (L : List ℕ) := (L.map (fun x => x%2)).sum
def U (d b : ℕ) := b*(d/2) + d*b.choose 2
def loss (d : ℕ) (L : List ℕ) := d*L.length - F d L

theorem G_cons (L R : List ℕ) (x : ℕ) : G L (x::R) = F x L + G L R := by
  induction L with
  | nil => simp [G,F]
  | cons y L ih =>
    change (Nat.gcd y x + F y R) + G L (x::R) =
      Nat.gcd x y + F x L + (F y R + G L R)
    rw [ih,Nat.gcd_comm y x]
    omega

theorem energy_eq (L : List ℕ) : 2 * energy L + oddCount L = G L L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change 2*(energy L + x/2 + F x L) + (x%2 + oddCount L) =
      Nat.gcd x x + F x L + G L (x::L)
    rw [G_cons,Nat.gcd_self]
    omega

theorem F_bounds (d : ℕ) (L : List ℕ) (hd : 0 < d) (hl : ∀ x ∈ L, 0 < x) :
    F d L ≤ d*L.length ∧ F d L ≤ L.sum := by
  induction L with
  | nil => simp [F]
  | cons x L ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hb⟩ := ih ht
    change Nat.gcd d x + F d L ≤ d*(x::L).length ∧ Nat.gcd d x + F d L ≤ (x::L).sum
    rw [List.length_cons,Nat.mul_succ,List.sum_cons]
    have := Nat.gcd_le_left x hd
    have := Nat.gcd_le_right d hx
    omega

theorem loss_eq (d : ℕ) (L : List ℕ) (hd : 0 < d) (hl : ∀ x ∈ L, 0 < x) :
    loss d L + F d L = d*L.length := Nat.sub_add_cancel (F_bounds d L hd hl).1

theorem U_succ (d b : ℕ) : U d (b+1) = U d b + d/2 + d*b := by
  unfold U
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  ring

theorem energy_restore (d r : ℕ) (L : List ℕ) (hd : 0 < d) (hl : ∀ x ∈ L, 0 < x) :
    energy (List.replicate r d ++ L) + U d L.length + loss d L*r =
      energy L + U d (L.length+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,energy,restore,Nat.gcd_self,
      ← Nat.add_assoc L.length r 1,U_succ]
    nlinarith only [ih,loss_eq d L hd hl]

theorem residual_length (d δ : ℕ) (L : List ℕ) (hd : 0 < d) (hl : ∀ x ∈ L, 0 < x)
    (hne : d ∉ L) (hs : L.sum ≤ d*L.length + δ) :
    L.length ≤ δ + 2*loss d L := by
  have aux : L.length + 2*F d L ≤ L.sum + d*L.length := by
    clear hs
    induction L with
    | nil => simp [F]
    | cons x L ih =>
      obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hl
      simp only [List.mem_cons,not_or] at hne
      have ha := ih ht hne.2
      have hb := Nat.gcd_le_left x hd
      have hc := Nat.gcd_le_right d hx
      change (x::L).length + 2*(Nat.gcd d x + F d L) ≤ _
      rw [List.length_cons,List.sum_cons,Nat.mul_succ]
      omega
  have := loss_eq d L hd hl
  omega

/-- Number of residual cycles after deleting all copies of d. -/
def residual (d : ℕ) (L : List ℕ) := (L.filter (fun x => x != d)).length

theorem row_gap (d δ x : ℕ) (L : List ℕ) (hx : 0 < x) (hl : ∀ y ∈ L, 0 < y)
    (hu : L.sum ≤ d*L.length + δ) (hv : d*L.length ≤ L.sum + δ) :
    2*F x L + (if x = d then 0 else L.length) ≤
      x*L.length + L.sum + (if x = d then 0 else δ) := by
  obtain ⟨ha,hb⟩ := F_bounds x L hx hl
  split
  · omega
  · rename_i h
    rcases lt_or_gt_of_ne h with hlt|hgt
    · have := Nat.mul_le_mul_right L.length (show x+1 ≤ d by omega)
      nlinarith
    · have := Nat.mul_le_mul_right L.length (show d+1 ≤ x by omega)
      nlinarith

theorem matrix_gap (d δ : ℕ) (R L : List ℕ) (hr : ∀ x ∈ R, 0 < x)
    (hl : ∀ x ∈ L, 0 < x) (hu : L.sum ≤ d*L.length + δ) (hv : d*L.length ≤ L.sum + δ) :
    2*G R L + residual d R * L.length ≤
      R.sum*L.length + R.length*L.sum + residual d R * δ := by
  induction R with
  | nil => simp [G,residual]
  | cons x R ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hr
    have row := row_gap d δ x L hx hl hu hv
    have eq : G (x::R) L = F x L + G R L := rfl
    rw [eq,List.sum_cons,List.length_cons]
    by_cases he : x = d
    · have h : residual d (x::R) = residual d R := by simp [residual,he]
      rw [h]
      rw [if_pos he,if_pos he] at row
      nlinarith only [row,ih ht]
    · have h : residual d (x::R) = residual d R + 1 := by simp [residual,he]
      rw [h]
      rw [if_neg he,if_neg he] at row
      nlinarith only [row,ih ht]

/-- Integer form of the large-residual energy bound, clearing denominator four. -/
theorem large_residual (d δ : ℕ) (L : List ℕ) (hl : ∀ x ∈ L, 0 < x)
    (hu : L.sum ≤ d*L.length + δ) (hv : d*L.length ≤ L.sum + δ) :
    4*energy L + residual d L * L.length ≤
      4*U d L.length + 2*(δ+1)*L.length + residual d L*δ := by
  have h := matrix_gap d δ L L hl hl hu hv
  have hc := congrArg (fun j => d*j) (two_choose L.length)
  have hm := Nat.mul_le_mul_right L.length (show d ≤ 2*(d/2)+1 by omega)
  unfold U
  dsimp only at hc
  nlinarith [energy_eq L,Nat.mul_le_mul_right L.length hu]

end GraphCounts.Decode
