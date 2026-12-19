import GraphCounts.LayerMachine

/-! A bounded search for the greatest common divisor of two unary
parameters. A threshold contributes one if a common divisor exceeds it. -/
namespace GraphCounts.While.Params
open Finset

def hits (x y i : ℕ) := ∑ j ∈ range (x+y+1), (1-(x%j+y%j))*(j-i)

theorem gcd_bound (x y : ℕ) : x.gcd y ≤ x+y := by
  by_cases h : x = 0
  · simp [h]
  · exact (Nat.gcd_le_left y (Nat.pos_of_ne_zero h)).trans (Nat.le_add_right _ _)

theorem hits_pos (x y i : ℕ) : 0 < hits x y i ↔ i < x.gcd y := by
  constructor
  · intro e
    by_contra! h
    apply (ne_of_gt e)
    apply sum_eq_zero
    intro j hj
    by_cases u : x%j+y%j = 0
    · have hd : j ∣ x.gcd y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega))
        (Nat.dvd_of_mod_eq_zero (by omega))
      have ht : j ≤ i := by
        by_cases v : x.gcd y = 0
        · have := mem_range.mp hj
          simp only [Nat.gcd_eq_zero_iff] at v
          omega
        · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero v) hd).trans h
      simp [Nat.sub_eq_zero_of_le ht]
    · rw [show 1-(x%j+y%j) = 0 by omega,zero_mul]
  · intro h
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨x.gcd y,
      mem_range.mpr (Nat.lt_succ_of_le (gcd_bound x y)),?_⟩
    rw [Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x y),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right x y)]
    simpa using h

theorem count_hits (x y : ℕ) :
    (∑ i ∈ range (x+y), if 0 < hits x y i then 1 else 0) = x.gcd y := by
  have e : (range (x+y)).filter (fun i => i < x.gcd y) = range (x.gcd y) := by
    ext i
    simp only [mem_filter,mem_range]
    have := gcd_bound x y
    omega
  simp only [hits_pos,sum_boole,e,card_range,Nat.cast_id]

variable {X : Type} {C : Params X} {x y i : X → ℕ}

theorem hits_large (a : C.Small x) (b : C.Small y) (c : C.Small i) :
    C.Large (fun z => hits (x z) (y z) (i z)) := by
  have t := (a.add b).succ
  have j := index_small t
  exact sum t (fun z k => (1-(x z%k+y z%k))*(k-i z))
    (((Small.const _ 1).sub (((a.weaken t).mod j).add ((b.weaken t).mod j))).mul
      (j.sub (c.weaken t))).large

theorem Small.gcd (a : C.Small x) (b : C.Small y) :
    C.Small (fun z => (x z).gcd (y z)) := by
  have t := a.add b
  refine Large.small ?_ t (fun z => gcd_bound _ _)
  simp only [← count_hits]
  refine sum t (fun z k => if 0 < hits (x z) (y z) k then 1 else 0) ?_
  have u := hits_large (a.weaken t) (b.weaken t) (index_small t)
  unfold Large
  convert u.branch (Large.const _ 1) (Large.const _ 0) using 1
  funext z
  dsimp only
  split <;> rfl

end GraphCounts.While.Params
