import GraphCounts.FamilyFold

/-! Closure under binary arithmetic, factorials and powers. The
exponent and factorial argument are available as unary counters.
The base and all intermediate accumulator values may be exponentially large. -/
namespace GraphCounts.While.Params
open Binary Mark.Joint Arithmetic
variable {X : Type} {C : Params X} {f g : X → ℕ}

theorem Large.bin (a : C.Large f) (b : C.Large g) (o : Op) :
    C.Large (fun x => o.eval (f x) (g x)) := by
  let h := Small.const C 1
  have e := fold h (b.weaken h) a o
  simpa only [terms,List.ofFn_succ,List.ofFn_zero,List.foldl_cons,List.foldl_nil] using e

theorem Large.add (a : C.Large f) (b : C.Large g) : C.Large (fun x => f x+g x) :=
  a.bin b .add

theorem Large.sub (a : C.Large f) (b : C.Large g) : C.Large (fun x => f x-g x) :=
  a.bin b .sub

theorem Large.mul (a : C.Large f) (b : C.Large g) : C.Large (fun x => f x*g x) :=
  a.bin b .mul

theorem Large.div (a : C.Large f) (b : C.Large g) : C.Large (fun x => f x/g x) :=
  a.bin b .div

theorem Large.mod (a : C.Large f) (b : C.Large g) : C.Large (fun x => f x%g x) :=
  a.bin b .mod

theorem ones (n : ℕ) :
    (List.ofFn (fun _ : Fin n => 1)).foldl Op.add.eval 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,ih]
    rfl

theorem Small.large (a : C.Small f) : C.Large f := by
  have e := fold a (Large.const (extend a) 1) (Large.const C 0) .add
  simpa only [terms,ones] using e

theorem powers (m n : ℕ) :
    (List.ofFn (fun _ : Fin n => m)).foldl Op.mul.eval 1 = m^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,ih,pow_succ]
    rfl

theorem Large.pow (a : C.Large f) (b : C.Small g) :
    C.Large (fun x => f x ^ g x) := by
  have e := fold b (a.weaken b) (Large.const C 1) .mul
  simpa only [terms,powers] using e

theorem factorials (n : ℕ) :
    (List.ofFn (fun i : Fin n => i.val+1)).foldl Op.mul.eval 1 = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,Nat.factorial_succ,mul_comm]
    change (List.ofFn (fun i : Fin n => i.val+1)).foldl Op.mul.eval 1 * (n+1) = _
    rw [ih]

theorem Small.fact (a : C.Small f) : C.Large (fun x => (f x).factorial) := by
  have b := ((index_small a).add (Small.const _ 1)).large
  have e := fold a b (Large.const C 1) .mul
  simpa only [terms,factorials] using e

theorem Large.shift (a : C.Small f) : C.Large (fun x => 2^(f x)) :=
  (Large.const _ 2).pow a

end GraphCounts.While.Params
