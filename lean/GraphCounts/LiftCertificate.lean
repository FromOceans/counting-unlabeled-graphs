import GraphCounts.BinaryValue

/-! Simulate a unary verifier on the value of a binary numeral.
The new witness length may depend on the input length only. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

def restrictBits {m k : ℕ} (b : m ≤ k) (w : Fin k → Bool) : Fin m → Bool :=
  fun i => w (Fin.castLE b i)

theorem take_bits {m k : ℕ} (b : m ≤ k) (w : Fin k → Bool) :
    (List.ofFn w).take m = List.ofFn (restrictBits b w) := by
  apply List.ext_getElem
  · simp [min_eq_left b]
  · intro i hi hj
    simp [restrictBits]

def fits {m k : ℕ} (b : m ≤ k) (P : (Fin m → Bool) → Prop) (w : Fin k → Bool) :=
  P (restrictBits b w) ∧ ∀ i, m ≤ i.val → w i ≠ true

def restrictEquiv {m k : ℕ} (b : m ≤ k) (P : (Fin m → Bool) → Prop) :
    {w // fits b P w} ≃ {w // P w} where
  toFun w := ⟨restrictBits b w.val,w.property.1⟩
  invFun w := ⟨fun i => if t : i.val < m then w.val ⟨i.val,t⟩ else false,by
    constructor
    · convert w.property using 1
      funext i
      simp [restrictBits]
    · intro i hi
      simp [not_lt.mpr hi]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change (if t : i.val < m then restrictBits b w.val ⟨i.val,t⟩ else false) = w.val i
    split
    · rfl
    · rename_i t
      exact (Bool.eq_false_iff.mpr (w.property.2 i (Nat.le_of_not_lt t))).symm
  right_inv w := by
    apply Subtype.ext
    funext i
    simp [restrictBits]

variable {q : ℕ → ℕ}

theorem room (h : NatPolynomial q) (x : Word) : q (value x) ≤ q (scale x) :=
  Decode.Row.poly_mono h (value_lt x).le

def narrow (h : NatPolynomial q) (z : Sample q) : Instance q :=
  ⟨value z.1,restrictBits (room h z.1) z.2⟩

theorem narrow_input (h : NatPolynomial q) :
    Preserves (certificates h) (binaryCert h) (narrow h) := by
  let C := binaryCert h
  have a : C.Small (fun z => value z.1) := Preserves.small (first_input h) value_small
  have b : C.Easy (fun z => List.ofFn z.2) := argument C true
  have e : C.Easy (fun z => List.ofFn (narrow h z).2) := by
    have r := b.first (a.poly h) (fun z => by rw [List.length_ofFn]; exact room h z.1)
    simpa only [take_bits (room h _)] using r
  intro f hf
  exact two_inputs (D := certificates h) (u := narrow h) a e id
    (by intro z i; cases i <;> rfl) a.bound hf

def lifted (h : NatPolynomial q) (P : Instance q → Prop) (z : Sample q) :=
  fits (room h z.1) (fun w => P ⟨value z.1,w⟩) z.2

theorem test_lifted (h : NatPolynomial q) {P : Instance q → Prop}
    (t : (certificates h).Checks P) : (binaryCert h).Checks (lifted h P) := by
  let C := binaryCert h
  obtain ⟨f,b,e⟩ := t
  have r : C.Checks (fun z => P (narrow h z)) := ⟨_,Preserves.small (narrow_input h) b,fun z => e _⟩
  refine Checks.and r ?_
  have a : C.Easy (fun z => List.ofFn z.2) := argument C true
  have m := (Preserves.small (first_input h) value_small).poly h
  have k := (Preserves.small (first_input h) scale_small).poly h
  apply all_fin k
  have i := index_small k
  refine ((m.weaken k).le i).imp ?_
  apply ((a.weaken k).bit i).not.congr
  intro z
  simp

theorem lift_count (h : NatPolynomial q) {P : Instance q → Prop}
    (t : (certificates h).Checks P) :
    SharpE (fun x => Nat.card {w : Fin (q (value x)) → Bool // P ⟨value x,w⟩}) :=
  ⟨_,h,lifted h P,test_lifted h t,fun x =>
    Nat.card_congr (restrictEquiv (room h x) (fun w => P ⟨value x,w⟩)).symm⟩

end GraphCounts.Padding
