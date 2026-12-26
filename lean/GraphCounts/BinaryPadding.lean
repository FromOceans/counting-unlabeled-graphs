import GraphCounts.WordScale

/-! Binary words in little-endian order. Appending a high one retains
all leading zeros. The natural time parameter is two to the word length. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

def scale (x : Word) : ℕ := 2^x.length
def code (x : Word) := value (x ++ [true])
def unpack (n : ℕ) := n.bits.dropLast

theorem code_bits (x : Word) : (code x).bits = x ++ [true] := by
  unfold code
  rw [← trim_eq]
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.cons_append,trim,ih]
    simp

theorem unpack_code (x : Word) : unpack (code x) = x := by
  rw [unpack,code_bits,List.dropLast_eq_take]
  simp

theorem code_lt (x : Word) : code x < 2*scale x := by
  have h := value_lt (x ++ [true])
  simpa [code,scale,pow_succ,Nat.mul_comm] using h

theorem scale_unpack (n : ℕ) : scale (unpack n) ≤ n+1 := by
  rw [scale,unpack,List.length_dropLast,Nat.size_eq_bits_len]
  by_cases e : n = 0
  · simp [e]
  · have h := Nat.size_pos.mpr (Nat.pos_of_ne_zero e)
    exact (Nat.lt_size.mp (show n.size-1 < n.size by omega)).trans (Nat.le_succ _)

def input : Params Word where
  Var := Unit
  arg x _ := x
  size := scale
  cap := id
  poly := .var
  bounded x _ := (Nat.lt_two_pow_self (n := x.length)).le

theorem code_small : input.Small code := by
  have a : input.Easy id := argument input ()
  have c : input.Large code := by
    unfold Large
    simp only [code_bits]
    exact a.append (Params.const _ [true])
  have w : input.Small scale := a.width.twicePow ⟨_,.var,fun _ => le_rfl⟩
  exact c.small ((Small.const _ 2).mul w) (fun x => (code_lt x).le)

theorem unpack_easy {X : Type} {C : Params X} {n : X → ℕ} (h : C.Small n) :
    C.Easy (fun z => unpack (n z)) := by
  have b : C.Easy (fun z => (n z).bits) := h.large
  simp only [unpack,List.dropLast_eq_take]
  exact b.first (b.width.sub (Small.const _ 1)) (fun _ => Nat.sub_le _ _)

abbrev Sample (q : ℕ → ℕ) := (x : Word) × (Fin (q (scale x)) → Bool)

def binaryCert {q : ℕ → ℕ} (h : NatPolynomial q) : Params (Sample q) where
  Var := Bool
  arg z b := if b then List.ofFn z.2 else z.1
  size z := scale z.1
  cap n := n + q n
  poly := NatPolynomial.var.add h
  bounded z b := by
    cases b
    · exact (input.bounded z.1 ()).trans (Nat.le_add_right _ _)
    · simp

/-- Single-exponential deterministic computation on binary words. -/
def FE (f : Word → ℕ) := input.Large f

/-- Count exponentially long certificates verified within single-exponential time. -/
def SharpE (f : Word → ℕ) :=
  ∃ (q : ℕ → ℕ) (h : NatPolynomial q) (P : Sample q → Prop),
    (binaryCert h).Checks P ∧ ∀ x, f x = Nat.card {w : Fin (q (scale x)) → Bool // P ⟨x,w⟩}

def DetE (L : Word → Prop) := input.Checks L

def NondetE (L : Word → Prop) :=
  ∃ (q : ℕ → ℕ) (h : NatPolynomial q) (P : Sample q → Prop),
    (binaryCert h).Checks P ∧ ∀ x, L x ↔ ∃ w, P ⟨x,w⟩

end GraphCounts.Padding
