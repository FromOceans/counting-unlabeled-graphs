import GraphCounts.LiteralBits

/-! Encode one operand and charge the integer operations for an address
or a literal. Copying its payload is measured by its encoded space. -/
namespace GraphCounts.Flat
open Register Arithmetic Stack

def operand (d : ℕ) : Ref → Arg × List Event
  | .imm n =>
    let z := encode n
    (.imm z.1,z.2)
  | .original i =>
    let e : Event := ⟨.add,i,d⟩
    (.back (List.replicate e.out ()),[e])
  | .result i =>
    let e : Event := ⟨.add,i,1⟩
    let f : Event := ⟨.sub,d,e.out⟩
    (.back (List.replicate f.out ()),[e,f])

theorem operand_eq (d : ℕ) (x : Ref) : (operand d x).1 = arg d x := by
  cases x with
  | imm n => simp only [operand,arg,(encode_spec n).1]
  | original | result => rfl

theorem slot_cost {d j r : ℕ} {x : Ref} (h : Position d x j) (hd : d ≤ r) (hj : j ≤ r) :
    cost (operand d x).2 ≤ 2*charge (r+2) := by
  have z := (Nat.lt_two_pow_self (n := r+2)).le
  cases h with
  | original i =>
    apply le_trans (cost_le (b := r+2) ?_)
    · exact Nat.mul_le_mul_right _ (show 1 ≤ 2 by decide)
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      exact ⟨le_trans (by omega : i ≤ r+2) z,le_trans (by omega : d ≤ r+2) z⟩
  | result i h =>
    apply cost_le
    intro e he
    simp [operand,Event.out,Op.eval] at he
    rcases he with rfl|rfl <;> constructor <;> apply le_trans _ z <;> dsimp <;> omega

theorem operand_cost {ι : Type} {d r : ℕ} {v : ι → Ref} {idx : ι → ℕ}
    (h : Aligned d v idx) (x : Src ι) (hd : d ≤ r) (hx : (Stack.address idx x).space ≤ r) :
    cost (operand d (resolve v x)).2 ≤ (Stack.address idx x).space*charge (r+2) := by
  cases x with
  | lit n =>
    simp only [Stack.address,Arg.space] at hx ⊢
    exact (encode_charge (n := n) (r := r) (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | slot i =>
    simp only [Stack.address,Arg.space,List.length_replicate] at hx ⊢
    exact (slot_cost (h i) hd (by omega)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end GraphCounts.Flat
