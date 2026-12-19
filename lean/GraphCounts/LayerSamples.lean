import GraphCounts.FamilySum
import GraphCounts.NewtonMachine
import GraphCounts.TapeHardness

/-! Uniform extraction of a coefficient of the first permutation layer
from a machine for exact graph counts. -/
namespace GraphCounts.While.Params
open Binary
variable {X : Type} {C : Params X} {d j : X → ℕ}

theorem Small.pairs (b : C.Small d) : C.Small (fun z => (d z).choose 2) := by
  have e (k : ℕ) : k.choose 2 = (k*k-k)/2 := by have := two_choose k; omega
  simp only [e]
  exact ((b.mul b).sub b).div (Small.const C 2)

theorem Small.origin (b : C.Small d) : C.Small (fun z => start (d z)) := by
  have e (k : ℕ) : start k = 64*((k+1)*(k+1))*(1-(1-k)) := by
    cases k <;> simp [start,pow_two]
  simp only [e]
  exact ((Small.const C 64).mul (b.succ.mul b.succ)).mul
    ((Small.const C 1).sub ((Small.const C 1).sub b))

theorem Small.graph (h : C.Small d) (g : GraphTapePoly) :
    C.Large (fun z => a (d z)) := h.apply_word (TapePoly.stack g)

noncomputable def sampleAt (d j : ℕ) :=
  let k := start d+j
  if d = 0 then a k else (k.factorial*a k / 2^(cut k d))%2^k

theorem sampleAt_eq (d j : ℕ) (hj : j ≤ 2*d) :
    sampleAt d j = binEval (coeff d) (2*d) (start d+j) := by
  have t := samples_eq d (fun i => a (query d i)) (fun _ => rfl) j hj
  rw [samples,cacheRow_eq _ (by omega),dif_pos (show j < 2*d+1 by omega)] at t
  exact t

theorem sample_large (g : GraphTapePoly) (b : C.Small d) (c : C.Small j) :
    C.Large (fun z => sampleAt (d z) (j z)) := by
  have h := b.origin.add c
  have u := h.graph g
  have v := ((h.fact.mul u).div (Large.shift (h.pairs.sub (h.mul b)))).mod (Large.shift h)
  have e := b.large.branch v u
  unfold Large
  convert e using 1
  funext z
  cases hh : d z <;> simp [sampleAt,cut,hh]

theorem coeff_large (g : GraphTapePoly) (h : C.Small d)
    (i : ∀ z, Fin (2*d z+1)) (u : C.Small (fun z => (i z).val)) :
    C.Large (fun z => coeff (d z) (i z).val) := by
  have D := (Small.const C 2).mul h
  have e := interpolate_large h.origin D (fun z => sampleAt (d z))
    (sample_large g (h.weaken D.succ) (index_small D.succ)) i u
  have hh (z : X) := interpolate_correct (sampleAt_eq (d z)) (i z).val
    (Nat.le_of_lt_succ (i z).isLt)
  simpa only [hh] using e

end GraphCounts.While.Params
