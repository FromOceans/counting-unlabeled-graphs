import GraphCounts.FamilySelect
import GraphCounts.EmitRows

/-! A reference is usable at every later stack depth, including inside
nested index loops. The emitted word contains the relative stack offset. -/
namespace GraphCounts.While.Params
open Binary Flat Stack Arithmetic
variable {X Y Z : Type} {C : Params X} {E : Params Y} {F : Params Z}

def Preserves (C : Params X) (E : Params Y) (u : Y → X) :=
  ∀ {f : X → Word}, C.Easy f → E.Easy (fun y => f (u y))

theorem Preserves.refl (C : Params X) : Preserves C C id := fun h => h

theorem Preserves.trans {u : Y → X} {v : Z → Y} (a : Preserves C E u) (b : Preserves E F v) :
    Preserves C F (u ∘ v) := fun h => b (a h)

theorem Preserves.small {u : Y → X} (a : Preserves C E u) {f : X → ℕ} (b : C.Small f) :
    E.Small (fun y => f (u y)) := a b

theorem Preserves.large {u : Y → X} (a : Preserves C E u) {f : X → ℕ} (b : C.Large f) :
    E.Large (fun y => f (u y)) := a b

theorem projection {n : X → ℕ} (a : C.Small n) : Preserves C (extend a) Sigma.fst :=
  fun h => h.weaken a

theorem Small.offset {f : X → ℕ} (a : C.Small f) :
    C.Easy (fun x => (Arg.back (List.replicate (f x) ())).pack) := by
  have e := concat a (Params.const _ [false])
  have b : C.Easy (fun x => List.replicate (f x) false) := by
    convert e using 1
    funext x
    generalize f x = k
    induction k with
    | zero => simp [Batch.chunks]
    | succ k ih => rw [Batch.chunks_succ,← ih]; simp [List.replicate_add]
  simpa only [Arg.pack,List.map_replicate,List.singleton_append] using
    (Params.const C [true]).append b.payload

def Usable (C : Params X) (r : X → Ref) :=
  ∀ ⦃Y : Type⦄ ⦃E : Params Y⦄ ⦃u : Y → X⦄, Preserves C E u →
    ∀ {d : Y → ℕ}, E.Small d → E.Easy (fun y => (Flat.arg (d y) (r (u y))).pack)

theorem Usable.pull {u : Y → X} (a : Preserves C E u) {r : X → Ref} (h : C.Usable r) :
    E.Usable (fun y => r (u y)) := by intro Z F t b d e; exact h (a.trans b) e

theorem Large.imm {f : X → ℕ} (h : C.Large f) : C.Usable (fun x => .imm (f x)) :=
  by intro Y E u b d e; exact Easy.immediate (b.large h)

theorem Small.original {f : X → ℕ} (h : C.Small f) : C.Usable (fun x => .original (f x)) :=
  by intro Y E u b k d; exact ((b.small h).add d).offset

theorem Small.result {f : X → ℕ} (h : C.Small f) : C.Usable (fun x => .result (f x)) :=
  by intro Y E u b k d; exact (d.sub ((b.small h).add (Small.const _ 1))).offset

theorem Usable.zero {f : X → ℕ} {r s : X → Ref} (a : C.Small f)
    (b : C.Usable r) (c : C.Usable s) :
    C.Usable (fun x => if f x = 0 then r x else s x) := by
  intro Y E u g d h
  have e := (g.small a).large.branch (c g h) (b g h)
  convert e using 1
  funext y
  cases e : f (u y) <;> simp [e]

theorem instruction_easy {d : X → ℕ} {r s : X → Ref}
    (o : Op) (a : C.Small d) (b : C.Usable r) (c : C.Usable s) :
    C.Easy (fun x => instruction (d x) o (r x) (s x)) :=
  (Params.const C (true::tag o)).append ((b (Preserves.refl C) a).append (c (Preserves.refl C) a))

theorem pieces_easy {n : X → ℕ} (h : C.Small n) (w : X → ℕ → Word)
    (e : (extend h).Easy (fun z => w z.1 z.2.val)) :
    C.Easy (fun x => pieces (n x) (w x)) := concat h e

end GraphCounts.While.Params
