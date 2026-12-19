import GraphCounts.FamilyNewton

/-! Uniform generation of the complete serialized Newton program, with
a variable degree, origin and output coefficient selected at runtime. -/
namespace GraphCounts.While.Params
open Flat Flat.NewtonLayout Binary Stack Register
variable {X : Type} {C : Params X} {x D : X → ℕ}

theorem Refs.inputs (C : Params X) : C.Refs (fun _ i => .original i) := by
  intro Y E u h i a
  exact a.original

theorem Usable.stop {r : X → Ref} {d : X → ℕ} (h : C.Usable r) (a : C.Small d) :
    C.Easy (fun z => (Program.stop (Flat.arg (d z) (r z))).pack) :=
  (Params.const C [false,false,false,false]).append (h (Preserves.refl C) a)

def newtonProgram (x D : ℕ) (i : Fin (D+1)) :=
  lower Fin.val i (Register.Code.newton x D)

theorem newton_pack (x D : ℕ) (i : Fin (D+1)) :
    (newtonProgram x D i).pack =
      bits x 0 D Ref.original D ++
      (Program.stop (Flat.arg (leave 0 D D) (coefficient 0 D Ref.original (D-i.val)))).pack :=
  Emits.lower_pack Fin.val i (newton_emit x 0 D Ref.original)

theorem uniform_newton (p : C.Small x) (b : C.Small D)
    (i : ∀ z, Fin (D z+1)) (u : C.Small (fun z => (i z).val)) :
    C.Easy (fun z => (newtonProgram (x z) (D z) (i z)).pack) := by
  simp only [newton_pack]
  have a := Small.const C 0
  have h := Refs.inputs C
  exact (h.newton p a b).append ((h.coef a b (b.sub u)).stop (a.leave b b))

theorem newton_tape {x D : ℕ → ℕ} (hx : root.Small x) (hd : root.Small D)
    (i : ∀ z, Fin (D z+1)) (hi : root.Small (fun z => (i z).val)) :
    TapePoly (fun z => (newtonProgram (x z) (D z) (i z)).pack) :=
  (to_stack (uniform_newton hx hd i hi)).tape

end GraphCounts.While.Params
