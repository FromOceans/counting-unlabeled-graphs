import GraphCounts.ExtremalAlgorithm

/-! Stability with equality candidates throughout d/2 ≤ k ≤ d. Transpositions and
three-cycles lose one orbit at each crossing. All other pairs can
be bounded by the smaller length. -/
namespace GraphCounts.BitLayer.Excess
open Decode

def off (x : ℕ) := x-4
def waste (L : List ℕ) := (L.map off).sum
def extra (L : List ℕ) := L.sum-2*L.length
def long (L : List ℕ) := L.length-L.count 2

theorem min_sum {L : List ℕ} (u : ∀ x ∈ L, 2 ≤ x) :
    2*L.length + L.count 3 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp u
    have v := ih b
    simp only [List.length_cons,List.sum_cons,List.count_cons,beq_iff_eq]
    split <;> omega

theorem extra_cons {x : ℕ} {L : List ℕ} (a : 2 ≤ x) (b : ∀ y ∈ L, 2 ≤ y) :
    extra (x::L) = x-2+extra L := by
  have := min_sum b
  unfold extra
  rw [List.sum_cons,List.length_cons]
  omega

theorem long_cons (x : ℕ) (L : List ℕ) :
    long (x::L) = long L + if x = 2 then 0 else 1 := by
  have := List.count_le_length (a := 2) (l := L)
  simp only [long,List.length_cons,List.count_cons,beq_iff_eq]
  split <;> omega

theorem waste_eq {L : List ℕ} (u : ∀ x ∈ L, 2 ≤ x) :
    waste L + 2*long L = extra L + L.count 3 := by
  induction L with
  | nil => simp [waste,extra,long]
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp u
    have i := ih b
    have w : waste (x::L) = off x + waste L := rfl
    simp only [w,long_cons,extra_cons a b,List.count_cons,beq_iff_eq,off]
    split_ifs <;> omega

theorem threes_odd (L : List ℕ) : L.count 3 ≤ oddCount L := by
  induction L with
  | nil => simp [oddCount]
  | cons x L ih =>
    change _ ≤ x%2 + oddCount L
    simp only [List.count_cons,beq_iff_eq]
    split <;> omega

theorem row_loss {x : ℕ} {L : List ℕ} (a : 2 ≤ x) (u : ∀ y ∈ L, 2 ≤ y) :
    F x L + (if x = 2 then L.count 3 else 0) + (if x = 3 then L.count 2 else 0) ≤
      2*L.length + (if x = 2 then 0 else extra L) := by
  induction L with
  | nil => simp [extra,F]
  | cons y L ih =>
    obtain ⟨b,h⟩ := List.forall_mem_cons.mp u
    have v := ih h
    have g := Nat.gcd_le_right x (show 0 < y by omega)
    have f := Nat.gcd_le_left y (show 0 < x by omega)
    have p : x = 2 → y = 3 → x.gcd y = 1 := by rintro rfl rfl; decide
    have q : x = 3 → y = 2 → x.gcd y = 1 := by rintro rfl rfl; decide
    have m : F x (y::L) = x.gcd y + F x L := rfl
    simp only [m,extra_cons b h,List.length_cons,List.count_cons,beq_iff_eq]
    split_ifs at v ⊢ <;> omega

theorem matrix_loss {L R : List ℕ} (u : ∀ x ∈ L, 2 ≤ x) (v : ∀ y ∈ R, 2 ≤ y) :
    G L R + R.count 2*L.count 3 + R.count 3*L.count 2 ≤
      2*R.length*L.length + long R*extra L := by
  induction R with
  | nil => simp [long,G,F]
  | cons x R ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp v
    have i := ih b
    have g := row_loss a u
    simp only [G_cons,long_cons,List.count_cons,beq_iff_eq,List.length_cons]
    split_ifs at g ⊢ <;> nlinarith only [g,i]

def slope (k r : ℕ) := max r (6*r-4*k-2)

theorem stability {L : List ℕ} {k r : ℕ} (u : ∀ x ∈ L, 2 ≤ x)
    (a : L.length = k) (s : L.sum = 2*k+r) :
    4*energy L + slope k r*waste L ≤ 4*k^2 + slope k r*r := by
  have w : extra L = r := by unfold extra; omega
  have t := matrix_loss u u
  rw [← energy_eq,w,a] at t
  have e := waste_eq u
  rw [w] at e
  have p : r ≤ slope k r := le_max_left _ _
  have q : 2*r ≤ slope k r + 4*L.count 2 + 2 := by
    have := Taper.twos L u
    unfold slope
    omega
  have i : L.count 3 ≤ long L := by
    unfold long
    have g : L.count 3 + L.count 2 ≤ L.length := by
      clear e t w s a q u
      induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.count_cons,List.length_cons,beq_iff_eq]
        split_ifs <;> omega
    omega
  have m := Nat.sub_add_cancel i
  nlinarith only [t,threes_odd L,congrArg (fun n => slope k r*n) e,
    Nat.mul_le_mul_left (L.count 3) q,
    Nat.mul_le_mul_left (2*(long L-L.count 3)) p,
    congrArg (fun n => n*r) m,congrArg (fun n => n*slope k r) m]

end GraphCounts.BitLayer.Excess
