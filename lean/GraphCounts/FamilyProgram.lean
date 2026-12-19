import GraphCounts.FamilyConcat
import GraphCounts.PostprocessCompose

/-! Encode literal arguments and execute a generated binary program
in the same parameter context. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Stack
variable {X : Type} {C : Params X}

def writer : Wiring Reader.Lane (Bool ⊕ Reader.Lane) where
  pick
    | .out => .inl false
    | i => .inr i
  route
    | .inl false => some .out
    | .inl true | .inr .out => none
    | .inr i => some i
  left i := by cases i <;> rfl
  right j i e := by
    rcases j with (b|j)
    · cases b <;> cases i <;> first | rfl | cases e
    · cases j <;> cases i <;> first | rfl | cases e

theorem Easy.payload {f : X → Word} (a : C.Easy f) :
    C.Easy (fun x => Stack.payload (f x)) := by
  obtain ⟨r,hr,u⟩ := a.length
  apply a.combine (const C []) (writer.lift Reader.write) (.inr .mem)
    (((NatPolynomial.const 6).mul hr).add (.const 5))
  intro x
  have h := Reader.write_exec [] [] (f x)
  rw [List.append_nil] at h
  have e := writer.call (s := Space.inputs Reader.Lane (f x) []) h
    (by funext i; cases i <;> rfl) rfl
  exact ⟨_,e.within.weaken (Nat.add_le_add (Nat.mul_le_mul_left 6 (u x)) le_rfl),rfl⟩

theorem Easy.immediate {f : X → Word} (a : C.Easy f) :
    C.Easy (fun x => (Arg.imm (f x)).pack) := (const C [false]).append a.payload

theorem execute {p : X → Program} {s : X → Store}
    (a : C.Easy (fun x => (p x).pack)) (b : C.Easy (fun x => storeBits (s x)))
    (c : C.Bound (fun x => serialWork (p x) (s x))) :
    C.Easy (fun x => (p x).eval (s x)) := by
  obtain ⟨r,hr,h⟩ := c
  apply a.combine b VM.interpreter (.inr .r) ((NatPolynomial.const 12).mul hr.square)
  intro x
  exact VM.supply (p x) (s x) _ (h x)

def Large (C : Params X) (f : X → ℕ) := C.Easy (fun x => (f x).bits)

theorem Large.const (C : Params X) (k : ℕ) : C.Large (fun _ => k) :=
  Params.const C k.bits

theorem Large.size {f : X → ℕ} (a : C.Large f) : C.Bound (fun x => (f x).size) := by
  simpa only [Nat.size_eq_bits_len] using Easy.length a

end GraphCounts.While.Params
