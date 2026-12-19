import GraphCounts.FamilyProgram
import GraphCounts.FoldProgram

/-! Uniform folds over polynomially many binary terms. A shared
accumulator controls bit growth even for an iterated product. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Stack Arithmetic
variable {X : Type} {C : Params X} {n : X → ℕ}

def terms (f : Index n → ℕ) (x : X) := List.ofFn (fun i : Fin (n x) => f ⟨x,i⟩)

theorem Large.chunk {f : X → ℕ} (h : C.Large f) (o : Op) :
    C.Easy (fun x => Fold.chunk o (f x)) :=
  (Params.const C (true::tag o)).append
    ((Params.const C (Arg.back []).pack).append (Easy.immediate h))

theorem fold_code (a : C.Small n) {f : Index n → ℕ} (b : (extend a).Large f) (o : Op) :
    C.Easy (fun x => (Fold.code o (terms f x)).pack) := by
  have e := (concat a (b.chunk o)).append (const C (Program.stop (.back [])).pack)
  simpa only [Fold.code_pack,terms,List.map_ofFn,Function.comp_def,Batch.chunks] using e

theorem Large.seed {f : X → ℕ} (h : C.Large f) :
    C.Easy (fun x => storeBits [(f x).bits]) := by
  simpa only [storeBits,List.append_nil] using Easy.payload h

theorem fold_bound (a : C.Small n) {f : Index n → ℕ} (b : (extend a).Large f)
    {g : X → ℕ} (c : C.Large g) (o : Op) :
    C.Bound (fun x => serialWork (Fold.code o (terms f x)) [(g x).bits]) := by
  obtain ⟨r,hr,u⟩ := (fold_code a b o).length
  obtain ⟨s,hs,v⟩ := c.size
  obtain ⟨t,ht,w⟩ := a.bound
  refine ⟨_,(ht.add (.const 1)).mul
    ((NatPolynomial.const 24).mul (((hs.add hr).add (.const 1)).square)),?_⟩
  intro x
  have e := u x
  simp only [program_length] at e
  have k := Fold.serial_le o (terms f x) (g x) [] (s (C.size x)+r (C.size x))
    (Nat.add_le_add (v x) e)
  have l : (terms f x).length = n x := by simp [terms]
  rw [l] at k
  exact k.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (w x) le_rfl))

theorem fold (a : C.Small n) {f : Index n → ℕ} (b : (extend a).Large f)
    {g : X → ℕ} (c : C.Large g) (o : Op) :
    C.Large (fun x => (terms f x).foldl o.eval (g x)) := by
  have e := execute (p := fun x => Fold.code o (terms f x)) (s := fun x => [(g x).bits])
    (fold_code a b o) c.seed (fold_bound a b c o)
  simpa only [Fold.code_eval] using e

theorem Large.weaken {f : X → ℕ} (h : C.Large f) (a : C.Small n) :
    (extend a).Large (fun z => f z.1) := Easy.weaken h a

end GraphCounts.While.Params
