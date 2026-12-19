import GraphCounts.UniformNewton

/-! Materialize a row of binary sample values and use an existing
program-work bound to discharge the serial interpreter bound. -/
namespace GraphCounts.While.Params
open Multi Binary Stack Mark.Joint
variable {X : Type} {C : Params X} {n : X → ℕ}

theorem table_eq {k : ℕ} (v : Fin k → ℕ) :
    storeBits (inputs v) = Batch.chunks (fun i => payload (v i).bits) := by
  induction k with
  | zero => simp [inputs,storeBits,Batch.chunks]
  | succ k ih =>
    have h := ih (fun i => v i.succ)
    simp only [inputs,Batch.chunks] at h
    rw [inputs,List.ofFn_succ,storeBits,h,Batch.chunks,List.ofFn_succ,List.flatten_cons]

theorem table (a : C.Small n) (v : ∀ x, Fin (n x) → ℕ)
    (b : (extend a).Large (fun z => v z.1 z.2)) :
    C.Easy (fun x => storeBits (inputs (v x))) := by
  simp only [table_eq]
  exact concat a (Easy.payload b)

theorem serial_of_work {p : X → Program} {s : X → Store}
    (a : C.Easy (fun x => storeBits (s x)))
    (b : C.Bound (fun x => (p x).work (s x))) :
    C.Bound (fun x => serialWork (p x) (s x)) := by
  obtain ⟨r,hr,u⟩ := a.length
  obtain ⟨t,ht,v⟩ := b
  have z := hr.add ((NatPolynomial.const 2).mul ht)
  refine ⟨_,(((NatPolynomial.const 4).mul z).add (.const 3)).mul ht,fun x => ?_⟩
  exact (serial_bound (p x) (s x) _ (Nat.add_le_add (u x) (Nat.mul_le_mul_left 2 (v x)))).trans
    (Nat.mul_le_mul_left _ (v x))

theorem tabular_eval (a : C.Small n) (v : ∀ x, Fin (n x) → ℕ)
    (b : (extend a).Large (fun z => v z.1 z.2))
    {p : X → Program} (h : C.Easy (fun x => (p x).pack))
    (c : C.Bound (fun x => (p x).work (inputs (v x)))) :
    C.Easy (fun x => (p x).eval (inputs (v x))) :=
  execute h (table a v b) (serial_of_work (p := p) (s := fun x => inputs (v x)) (table a v b) c)

end GraphCounts.While.Params
