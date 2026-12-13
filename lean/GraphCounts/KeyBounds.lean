import GraphCounts.StaticTest

/-! Polynomial bounds for the arguments of the fixed predicate. The
coordinate of each slot is fixed in the syntax. A bound may therefore
depend on that coordinate, even for an arbitrary finite plan. -/
namespace GraphCounts.Filter
open Arithmetic Decode Decode.Row Decode.Row.Tables Mark.Joint Finset

structure Case (c K : ℕ) where
  n : ℕ
  q : ℕ
  d : ℕ
  s : Fin (c+(K+K)) → ℕ
  u : Target (c+(K+K))
  hs : ∀ j, s j ≤ groupBudget (d+1) K
  hc : ∀ j, u.cycles j ≤ groupBudget (d+1) K
  hf : ∀ j, u.fixed j ≤ groupBudget (d+1) K
  hm : ∀ j l, u.matrix j l ≤ groupBudget (d+1) K * groupBudget (d+1) K

namespace Case
variable {c K : ℕ}

def size (i : Case c K) := i.n+i.q+i.d+1
def env (i : Case c K) :=
  environment K i.n i.q i.d i.s i.u

theorem m_le (i : Case c K) : i.env.m ≤ i.size := by
  change i.d+1 ≤ i.n+i.q+i.d+1
  omega

theorem radius_le (i : Case c K) : i.env.r ≤ commonRadius i.size K :=
  poly_mono (common_poly K) i.m_le

def pointCap (K j r : ℕ) := 2*((commonRadius r K+1)*256)^(4*2^j)

theorem point_poly (K j : ℕ) : NatPolynomial (pointCap K j) :=
  (NatPolynomial.const 2).mul ((((common_poly K).add (.const 1)).mul (.const 256)).pow (4*2^j))

theorem point_bound (i : Case c K) (j : ℕ) :
    (searchBand i.env.r i.env.m j).1 ≤ pointCap K j i.size ∧
    (searchBand i.env.r i.env.m j).2 ≤ pointCap K j i.size := by
  have a := search_spec (common_ge (i.d+1) K) j
  have b : (searchBand i.env.r i.env.m j).2 ≤ pointCap K j i.size :=
    (a.2.2.1.trans (scale_bound _ (le_refl j))).trans (poly_mono (point_poly K j) i.m_le)
  exact ⟨a.2.1.trans b,b⟩

theorem endpoint_bound (a : Cut (c+(K+K))) :
    FeeBound size (fun i : Case c K => i.env.endpoint a) := by
  cases a with
  | low j => exact ⟨_,point_poly K j,fun i => (i.point_bound j).1⟩
  | high j => exact ⟨_,point_poly K j,fun i => (i.point_bound j).2⟩
  | aux x => exact ⟨_,endpoint_poly K,fun i =>
      (cutoff_le (i.d+1) x).trans (poly_mono (endpoint_poly K) i.m_le)⟩

theorem key_bound (a : Key (c+(K+K))) :
    FeeBound size (fun i : Case c K => i.env.read a) := by
  have g (i : Case c K) : groupBudget (i.d+1) K ≤ groupBudget i.size K :=
    poly_mono (budget_poly K) i.m_le
  cases a with
  | size j => exact ⟨_,budget_poly K,fun i =>
      (i.hs j).trans (g i)⟩
  | cycles j => exact ⟨_,budget_poly K,fun i =>
      (i.hc j).trans (g i)⟩
  | fixed j => exact ⟨_,budget_poly K,fun i =>
      (i.hf j).trans (g i)⟩
  | matrix j l => exact ⟨_,(budget_poly K).mul (budget_poly K),fun i =>
      (i.hm j l).trans (Nat.mul_le_mul (g i) (g i))⟩
  | point a => exact endpoint_bound a
  | count a =>
    obtain ⟨P,hP,u⟩ := endpoint_bound a
    refine ⟨P,hP,fun i => ?_⟩
    exact ((card_filter_le _ _).trans (card_range _).le).trans (u i)
  | mass a =>
    obtain ⟨P,hP,u⟩ := endpoint_bound a
    refine ⟨_,hP.square,fun i => ?_⟩
    have h := prefix_le (u i)
    rw [sum_val] at h
    exact h
  | param a =>
    refine ⟨_,.var,fun i => ?_⟩
    cases a <;> simp only [Env.read,env,environment,Parameter.get,size] <;> omega
  | radius => exact ⟨_,common_poly K,radius_le⟩
  | denom =>
    exact ⟨_,((common_poly K).add (.const 1)).mul (.const 256),fun i =>
      (denominator_bounds i.env.r).2.trans (Nat.mul_le_mul_right _
        (Nat.add_le_add_right i.radius_le 1))⟩

theorem bounded (c K : ℕ) : Bounded size (fun i : Case c K => i.env.read) := by
  intro j
  obtain ⟨P,hP,g⟩ := key_bound j
  exact Scalar.input hP (fun i => (g i).trans Nat.lt_two_pow_self.le)

end Case
end GraphCounts.Filter
