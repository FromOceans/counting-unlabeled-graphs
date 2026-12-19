import GraphCounts.FamilyArithmetic

/-! Use a binary test to mask a word. A polynomially bounded binary
value can then be expanded into unary by threshold tests in parallel
with the bounded concatenation construction. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Call
variable {X : Type} {C : Params X} {f g : X → ℕ}

def mask : Code (Bool ⊕ Unit) Bool :=
  .branch (fun w => (w (.inl false)).isSome)
    ((Move.pair (.inl true : Bool ⊕ Unit) (.inr ()) (by decide)).lift (Move.move false)) last

theorem mask_exec (x : ℕ) (s : Word) :
    ∃ t, Within mask (Space.inputs Unit x.bits s.reverse) t (2*s.length+2) ∧
      t (.inr ()) = if 0 < x then s else [] := by
  have e : ((column (Space.inputs Unit x.bits s.reverse) 0 (.inl false)).isSome) =
      !x.bits.isEmpty := by
    change (x.bits[0]?).isSome = _
    cases x.bits <;> rfl
  by_cases h : 0 < x
  · rw [if_pos h]
    have a := Move.reverse_exec s.reverse []
    rw [List.append_nil,List.reverse_reverse,List.length_reverse] at a
    have b := (Move.pair (.inl true : Bool ⊕ Unit) (.inr ()) (by decide)).call
      (s := Space.inputs Unit x.bits s.reverse) a (by funext i; cases i <;> rfl) rfl
    rw [show 2*s.length+2 = 1+(2*s.length+1) by omega]
    exact ⟨_,(Exec.yes (e.trans ((nonempty_bits x).mpr h)) b).within,rfl⟩
  · rw [if_neg h]
    have u := Bool.eq_false_iff.mpr (fun t => h ((nonempty_bits x).mp t))
    have b : Exec last (Space.inputs Unit x.bits s.reverse)
        (Space.inputs Unit x.bits s.reverse) 1 := Exec.act _ _
    exact ⟨_,(Exec.no (e.trans u) b).within.weaken (by omega),rfl⟩

theorem Large.mask {w : X → Word} (a : C.Large f) (b : C.Easy w) :
    C.Easy (fun x => if 0 < f x then w x else []) := by
  obtain ⟨r,hr,h⟩ := b.length
  apply Easy.combine a b.reverse Params.mask (.inr ())
    (((NatPolynomial.const 2).mul hr).add (.const 2))
  intro x
  obtain ⟨s,e,u⟩ := mask_exec (f x) (w x)
  exact ⟨s,e.weaken (Nat.add_le_add (Nat.mul_le_mul_left _ (h x)) le_rfl),u⟩

theorem Large.branch {u v : X → Word} (a : C.Large f) (b : C.Easy u) (c : C.Easy v) :
    C.Easy (fun x => if 0 < f x then u x else v x) := by
  have e := (a.mask b).append (((Large.const C 1).sub a).mask c)
  convert e using 1
  funext x
  split_ifs <;> simp_all

theorem thresholds (n x : ℕ) :
    Batch.chunks (fun i : Fin n => if 0 < x-i.val then [true] else []) = unary (min n x) := by
  induction n with
  | zero => simp [Batch.chunks,unary]
  | succ n ih =>
    rw [Batch.chunks_succ]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]
    split
    · next h =>
      rw [min_eq_left (by omega : n ≤ x),min_eq_left (by omega : n+1 ≤ x)]
      simp [unary,List.replicate_add]
    · next h =>
      rw [min_eq_right (by omega : x ≤ n),min_eq_right (by omega : x ≤ n+1),List.append_nil]

theorem Large.small (a : C.Large f) (b : C.Small g) (h : ∀ x, f x ≤ g x) : C.Small f := by
  have v := concat b (((a.weaken b).sub (index_small b).large).mask (Params.const _ [true]))
  unfold Small
  convert v using 1
  funext x
  simpa only [min_eq_right (h x)] using (thresholds (g x) (f x)).symm

theorem Small.sub (a : C.Small f) (b : C.Small g) : C.Small (fun x => f x-g x) :=
  (a.large.sub b.large).small a (fun _ => Nat.sub_le _ _)

theorem Small.div (a : C.Small f) (b : C.Small g) : C.Small (fun x => f x/g x) :=
  (a.large.div b.large).small a (fun _ => Nat.div_le_self _ _)

theorem Small.mod (a : C.Small f) (b : C.Small g) : C.Small (fun x => f x%g x) :=
  (a.large.mod b.large).small a (fun _ => Nat.mod_le _ _)

end GraphCounts.While.Params
