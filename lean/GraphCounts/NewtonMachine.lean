import GraphCounts.FamilyTable

/-! End-to-end uniform computation of a Newton coefficient. This
includes constructing the instructions and serializing all samples.
The coefficient bound is valid even for arbitrary nonnegative samples. -/
namespace GraphCounts.While.Params
open Stack Arithmetic Mark.Joint Register

def interpolationCost (r : ℕ) := FiniteDecoder.bound (r+1) (newtonBudget r) (r+1)

theorem interpolation_poly : NatPolynomial interpolationCost :=
  FiniteDecoder.bound_poly (NatPolynomial.var.add (.const 1)) newton_poly
    (NatPolynomial.var.add (.const 1))

def values (D : ℕ) (f : ℕ → ℕ) := fun i : Fin (D+1) => f i.val

theorem newton_work {x D r : ℕ} (f : ℕ → ℕ) (i : Fin (D+1))
    (a : x ≤ r) (b : D ≤ r) (c : Newton.bounded D r f) :
    (newtonProgram x D i).work (inputs (values D f)) ≤ interpolationCost r := by
  let p := Register.Code.newton x D
  let v := values D f
  obtain ⟨e,h⟩ := Register.Code.newton_spec x D f v (fun _ => rfl)
  have w : p.costAt v ≤ newtonBudget r := h.trans (newton_cost c a b le_rfl)
  have hs : (inputs v).length + p.gates ≤ r+1+newtonBudget r := by
    rw [inputs,List.length_ofFn]
    exact Nat.add_le_add (Nat.succ_le_succ b) ((p.gates_le v).trans w)
  have z : ((p.run v).1 i).size ≤ r+1 := by
    unfold p
    rw [e,reconstruct_eq]
    exact Arithmetic.bits (Newton.coefficients c i.val (by omega))
  exact (lower_work i p (Stack.initial v) hs).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ w)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 z) _))

theorem newton_value (x D : ℕ) (f : ℕ → ℕ) (i : Fin (D+1)) :
    (newtonProgram x D i).eval (inputs (values D f)) = (interpolate x D f i.val).bits := by
  have e := (Register.Code.newton_spec x D f (values D f) (fun _ => rfl)).1
  rw [newtonProgram,lower_eval _ _ (Stack.initial _),e,reconstruct_eq]

variable {X : Type} {C : Params X} {x D : X → ℕ}

theorem interpolate_large (a : C.Small x) (b : C.Small D) (f : X → ℕ → ℕ)
    (c : (extend b.succ).Large (fun z => f z.1 z.2.val))
    (i : ∀ z, Fin (D z+1)) (u : C.Small (fun z => (i z).val)) :
    C.Large (fun z => interpolate (x z) (D z) (f z) (i z).val) := by
  obtain ⟨r,hr,h⟩ := a.bound
  obtain ⟨s,hs,g⟩ := b.bound
  obtain ⟨t,ht,v⟩ := c.size
  let m := fun j => r j+s j+t j
  have hm : NatPolynomial m := (hr.add hs).add ht
  let p := fun z => newtonProgram (x z) (D z) (i z)
  have w : C.Bound (fun z => (p z).work (inputs (values (D z) (f z)))) := by
    refine ⟨_,interpolation_poly.comp hm,fun z => ?_⟩
    have e := h z
    have l := g z
    refine newton_work (r := m (C.size z)) _ _ (by unfold m; omega) (by unfold m; omega) ?_
    intro j hj
    have q : (f z j).size ≤ t (C.size z) := v ⟨z,⟨j,Nat.lt_succ_of_le hj⟩⟩
    exact (Nat.size_le.mp (q.trans (Nat.le_add_left _ _))).le
  have e := tabular_eval b.succ (fun z => values (D z) (f z)) c (p := p)
    (uniform_newton a b i u) w
  simpa only [p,newton_value] using e

end GraphCounts.While.Params
