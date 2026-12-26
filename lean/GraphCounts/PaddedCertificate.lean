import GraphCounts.BinaryPadding

/-! Only zero extension is accepted in the unused suffix. This makes
the padding parsimonious, even on inputs whose binary word starts with zeros. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

variable {q : ℕ → ℕ}
def wide (q : ℕ → ℕ) (n : ℕ) := q (n+1)

theorem wide_poly (h : NatPolynomial q) : NatPolynomial (wide q) :=
  h.comp (NatPolynomial.var.add (.const 1))

def keep (h : NatPolynomial q) (z : Instance (wide q)) : Sample q :=
  ⟨unpack z.1,fun i => z.2 (Fin.castLE (Decode.Row.poly_mono h (scale_unpack z.1)) i)⟩

def zeroTail (q : ℕ → ℕ) (z : Instance (wide q)) :=
  ∀ i, q (scale (unpack z.1)) ≤ i.val → z.2 i ≠ true

theorem keep_prefix (h : NatPolynomial q) (z : Instance (wide q)) :
    (List.ofFn z.2).take (q (scale (unpack z.1))) = List.ofFn (keep h z).2 := by
  have v : q (scale (unpack z.1)) ≤ wide q z.1 := Decode.Row.poly_mono h (scale_unpack z.1)
  apply List.ext_getElem
  · simp [keep,min_eq_left v]
  · intro i hi hj
    simp [keep]

theorem length_small (h : NatPolynomial q) :
    (certificates (wide_poly h)).Small (fun z => q (scale (unpack z.1))) := by
  have a : (certificates (wide_poly h)).Small (fun z => z.1) :=
    argument (certificates (wide_poly h)) false
  have u := unpack_easy a
  exact (u.width.twicePow ⟨_,NatPolynomial.var.add (.const 1),fun z => scale_unpack z.1⟩).poly h

theorem preserve_cert (h : NatPolynomial q) :
    Preserves (binaryCert h) (certificates (wide_poly h)) (keep h) := by
  let C := certificates (wide_poly h)
  have a : C.Small (fun z => z.1) := argument C false
  have b : C.Easy (fun z => List.ofFn z.2) := argument C true
  have e : C.Easy (fun z => List.ofFn (keep h z).2) := by
    simp only [← keep_prefix]
    exact b.first (length_small h) (fun z => by
      rw [List.length_ofFn]
      exact Decode.Row.poly_mono h (scale_unpack z.1))
  intro f hf
  exact two_inputs (D := binaryCert h) (u := keep h) (unpack_easy a) e id (by intro z i; cases i <;> rfl)
    ⟨_,NatPolynomial.var.add (.const 1),fun z => scale_unpack z.1⟩ hf

theorem test_suffix (h : NatPolynomial q) :
    (certificates (wide_poly h)).Checks (zeroTail q) := by
  let C := certificates (wide_poly h)
  have a : C.Small (fun z => z.1) := argument C false
  have b : C.Easy (fun z => List.ofFn z.2) := argument C true
  have s := a.poly (wide_poly h)
  unfold zeroTail
  apply all_fin s
  have i := index_small s
  refine ((length_small h |>.weaken s).le i).imp ?_
  apply ((b.weaken s).bit i).not.congr
  intro z
  simp

def accepted (h : NatPolynomial q) (P : Sample q → Prop) (z : Instance (wide q)) :=
  P (keep h z) ∧ zeroTail q z

theorem test_accepted (h : NatPolynomial q) {P : Sample q → Prop}
    (a : (binaryCert h).Checks P) : (certificates (wide_poly h)).Checks (accepted h P) := by
  obtain ⟨f,b,e⟩ := a
  have v : Preserves (binaryCert h) (certificates (wide_poly h)) (keep h) := preserve_cert h
  have u : (certificates (wide_poly h)).Checks (fun z => P (keep h z)) :=
    ⟨_,v.small b,fun z => e _⟩
  exact u.and (test_suffix h)

def pad (q : ℕ → ℕ) (n : ℕ) (w : Fin (q (scale (unpack n))) → Bool) :
    Fin (wide q n) → Bool := fun i =>
  if b : i.val < q (scale (unpack n)) then w ⟨i.val,b⟩ else false

theorem keep_pad (h : NatPolynomial q) (n : ℕ) (w : Fin (q (scale (unpack n))) → Bool) :
    (keep h ⟨n,pad q n w⟩).2 = w := by
  funext i
  simp [keep,pad]

def certEquiv (h : NatPolynomial q) (P : Sample q → Prop) (n : ℕ) :
    {w : Fin (wide q n) → Bool // accepted h P ⟨n,w⟩} ≃
    {w : Fin (q (scale (unpack n))) → Bool // P ⟨unpack n,w⟩} where
  toFun w := ⟨(keep h ⟨n,w.val⟩).2,w.property.1⟩
  invFun w := ⟨pad q n w.val,by
    constructor
    · change P ⟨unpack n,(keep h ⟨n,pad q n w.val⟩).2⟩
      rw [keep_pad]
      exact w.property
    · intro i b
      simp [pad,not_lt.mpr b]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change pad q n (keep h ⟨n,w.val⟩).2 i = w.val i
    unfold pad
    split
    · rfl
    · rename_i b
      exact (Bool.eq_false_iff.mpr (w.property.2 i (Nat.le_of_not_lt b))).symm
  right_inv w := Subtype.ext (keep_pad h n w.val)

theorem unary_pad {f : Word → ℕ} (h : SharpE f) :
    UnaryCounting (fun n => f (unpack n)) := by
  obtain ⟨q,b,P,e,t⟩ := h
  convert cert_count (wide_poly b) (test_accepted b e) using 1
  funext n
  exact (t _).trans (Nat.card_congr (certEquiv b P n).symm)

end GraphCounts.Padding
