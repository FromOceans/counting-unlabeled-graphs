import GraphCounts.PrimeRoundTree

/-! Split by the next prime, after dividing out a common prefix g.
Discard all factors at least p on the high side. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal

def HighAt (S g p i : ℕ) := i ≤ S ∧ g ∣ i ∧ 0 < i/g ∧ p ≤ (word (i/g)).headD 0
def LowAt (S g p i : ℕ) := i ≤ S ∧ g ∣ i ∧ 0 < i/g ∧ (word (i/g)).headD 0 < p
def highPart (g p i : ℕ) := project (p-1) (word (i/g))
def lowPart (g i : ℕ) := i/g

def Fits (S p c : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  0 < f i ∧ f i ≤ S ∧ (word (f i)).headD 0 < p ∧ c*f i ≤ i

variable {S g p x y : ℕ}

theorem high_fit (b : 0 < p) (h : HighAt S g p x) :
    Fits S p (g*p) (highPart g p) x := by
  obtain ⟨s,v,u,l⟩ := h
  have t := word_valid (x/g)
  have r := word_prod u
  have z : p*highPart g p x ≤ x/g := by
    unfold highPart
    generalize word (x/g) = w at l t r ⊢
    cases w with
    | nil => simp at l; omega
    | cons q w =>
      rw [List.headD_cons] at l
      rw [project,if_neg (show ¬ q ≤ p-1 by omega),← r,List.prod_cons]
      exact Nat.mul_le_mul l (project_smooth _ (tail_valid t)).2.2
  have c := project_smooth (p-1) t
  rw [Nat.sub_add_cancel b] at c
  exact ⟨c.1,c.2.2.trans (r.le.trans ((Nat.div_le_self _ _).trans s)),c.2.1,
    by rw [mul_assoc]; exact (Nat.mul_le_mul_left _ z).trans (Nat.mul_div_le _ _)⟩

theorem low_fit (h : LowAt S g p y) : Fits S p g (lowPart g) y :=
  ⟨h.2.2.1,(Nat.div_le_self _ _).trans h.1,h.2.2.2,Nat.mul_div_le _ _⟩

theorem split_gcd (l : HighAt S g p x) (r : LowAt S g p y) :
    x.gcd y = g * (highPart g p x).gcd (lowPart g y) := by
  have v := project_gcd (word_valid (x/g)) (word_valid (y/g))
    (show (word (y/g)).headD 0 ≤ p-1 by have := r.2.2.2; omega)
  rw [word_prod r.2.2.1,word_prod l.2.2.1] at v
  unfold highPart lowPart
  rw [v,← Nat.gcd_mul_left,Nat.mul_div_cancel' l.2.1,Nat.mul_div_cancel' r.2.1]

theorem split_join {L K : List ℕ} (l : ∀ i ∈ L, HighAt S g p i)
    (r : ∀ j ∈ K, LowAt S g p j) :
    G L K = g * G (L.map (highPart g p)) (K.map (lowPart g)) := by
  have v (i) (hi : i ∈ L) : F i K = g * F (highPart g p i) (K.map (lowPart g)) := by
    simp only [F,List.map_map,Function.comp_def]
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun j hj => split_gcd (l i hi) (r j hj)
  unfold G
  rw [List.map_map,← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left v

end
end GraphCounts.BitLayer.OnePass.Cut
