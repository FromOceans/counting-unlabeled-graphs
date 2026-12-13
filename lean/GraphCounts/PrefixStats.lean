import GraphCounts.KeyBounds

/-! Generate the cardinality and mass of a prime prefix from a single
trial scan. Include the cost of summing its entries. -/
namespace GraphCounts.Filter
open Arithmetic Decode Mark.Joint Finset

def stats (b : ℕ) :=
  let l := interval 0 b
  let z := collect (l.map fun x => (x,0))
  (l.length,z.1,intervalFee 0 b + l.length + z.2)

theorem zero_interval (b : ℕ) : primeBand 0 b = initialPrimes b := by
  ext x
  simp [mem_band,initialPrimes]

theorem stats_count (b : ℕ) : (stats b).1 = (initialPrimes b).card := by
  simp only [stats,interval_len,zero_interval]

theorem stats_sum (b : ℕ) : (stats b).2.1 = ∑ x ∈ initialPrimes b, x := by
  have nd : (interval 0 b).Nodup := List.nodup_range.filter _
  simp only [stats,collect_val,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ nd,interval_set,zero_interval]

theorem stats_bound :
    ∃ P, NatPolynomial P ∧ ∀ {b r : ℕ}, b ≤ r → (stats b).2.2 ≤ P r := by
  obtain ⟨P,hP,g⟩ := interval_bound
  have w := NatPolynomial.var
  refine ⟨_,(hP.add w).add (w.mul (charge_poly.comp w.square)),?_⟩
  intro b r hb
  have a := (interval_le 0 b).trans hb
  have u : (stats b).2.1 ≤ 2^(r^2) := by
    rw [stats_sum]
    have e := Row.Tables.prefix_le hb
    rw [sum_val] at e
    exact e.trans Nat.lt_two_pow_self.le
  have z := collect_cost ((interval 0 b).map fun x => (x,0)) u
  simp only [List.map_map,Function.comp_def,List.length_map,List.map_const',
    List.sum_replicate,smul_zero,zero_add] at z
  exact Nat.add_le_add (Nat.add_le_add (g (Nat.zero_le _) hb) a)
    (z.trans (Nat.mul_le_mul_right _ a))

variable {k : ℕ}

def Env.fast (v : Env k) : Key k → ℕ
  | .count a => (stats (v.endpoint a)).1
  | .mass a => (stats (v.endpoint a)).2.1
  | a => v.read a

theorem Env.fast_eq (v : Env k) : v.fast = v.read := by
  funext a
  cases a <;> simp only [fast,read,stats_count,stats_sum]

def Env.extra (v : Env k) : Key k → ℕ
  | .count a | .mass a => (stats (v.endpoint a)).2.2
  | _ => 0

theorem stats_fee {c K : ℕ} (a : Cut (c+(K+K))) :
    FeeBound Case.size (fun i : Case c K => (stats (i.env.endpoint a)).2.2) := by
  obtain ⟨P,hP,g⟩ := stats_bound
  obtain ⟨Q,hQ,h⟩ := Case.endpoint_bound a
  exact ⟨_,hP.comp hQ,fun i => g (h i)⟩

theorem extra_bound {c K : ℕ} (a : Key (c+(K+K))) :
    FeeBound Case.size (fun i : Case c K => i.env.extra a) := by
  cases a with
  | count a | mass a => exact stats_fee a
  | _ => exact ⟨_,.const 0,fun _ => le_rfl⟩

end GraphCounts.Filter
