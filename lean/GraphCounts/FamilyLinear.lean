import GraphCounts.FamilyRef
import GraphCounts.EmitLinear

/-! Uniform generation of binomial literals and of each multiply-add
pair in the forward compiler's linear forms. -/
namespace GraphCounts.While.Params
open Binary Flat Stack Arithmetic
variable {X Y : Type} {C : Params X} {E : Params Y}
variable {d i k x : X → ℕ} {v : X → ℕ → Ref}

theorem Small.choose (a : C.Small x) (b : C.Small i) :
    C.Large (fun z => fastChoose (x z) (i z)) := by
  have t := a.fact.div (b.fact.mul (a.sub b).fact)
  have h := (b.sub a).large.branch (Params.const C []) t
  unfold Large
  convert h using 1
  funext z
  simp only [fastChoose]
  by_cases e : i z ≤ x z
  · simp [e,Nat.sub_eq_zero_of_le e]
  · simp [e,Nat.sub_pos_of_lt (lt_of_not_ge e)]

def Refs (C : Params X) (v : X → ℕ → Ref) :=
  ∀ ⦃Y : Type⦄ ⦃E : Params Y⦄ ⦃u : Y → X⦄, Preserves C E u →
    ∀ {i : Y → ℕ}, E.Small i → E.Usable (fun y => v (u y) (i y))

theorem Refs.pull {u : Y → X} (b : C.Refs v) (h : Preserves C E u) :
    E.Refs (fun y => v (u y)) := by
  intro Z F t a j c
  exact b (h.trans a) c

theorem Refs.atIndex (b : C.Refs v) (a : C.Small i) :
    C.Usable (fun z => v z (i z)) := b (Preserves.refl C) a

theorem Small.succ (a : C.Small i) : C.Small (fun z => i z+1) := a.add (Small.const C 1)

theorem Small.acc (a : C.Small d) (b : C.Small i) :
    C.Usable (fun z => accumulator (d z) (i z)) :=
  Usable.zero (r := fun _ => .imm 0) (s := fun z => .result (d z+2*i z-1)) b (Large.const C 0).imm
    (((a.add ((Small.const C 2).mul b)).sub (Small.const C 1)).result)

theorem term_easy {idx : ℕ → ℕ} (a : C.Small x) (b : C.Small d)
    (c : C.Small i) (e : C.Small (fun z => idx (i z))) (h : C.Refs v) :
    C.Easy (fun z => termBits (x z) idx (d z) (v z) (i z)) := by
  have m := b.add ((Small.const C 2).mul c)
  exact (instruction_easy .mul m (a.choose e).imm (h.atIndex c)).append
    (instruction_easy .add m.succ (b.acc c) m.result)

theorem diff_easy (a : C.Small k) (b : C.Small d) (h : C.Refs v) :
    C.Easy (fun z => diffBits (k z) (d z) (v z)) := by
  let j := index_small a
  let r := h.pull (projection a)
  exact concat a (instruction_easy .sub ((b.weaken a).add j)
    (r.atIndex j.succ) (r.atIndex j))

theorem back_easy {u : X → Ref} (a : C.Small x) (b : C.Small k) (c : C.Small d)
    (e : C.Usable u) (h : C.Refs v) :
    C.Easy (fun z => backBits (x z) (k z) (d z) (u z) (v z)) := by
  have t := term_easy (idx := Nat.succ) (a.weaken b) (c.weaken b)
    (index_small b) (index_small b).succ (h.pull (projection b))
  exact (concat b t).append
    (instruction_easy .sub (c.add ((Small.const C 2).mul b)) e (c.acc b))

end GraphCounts.While.Params
