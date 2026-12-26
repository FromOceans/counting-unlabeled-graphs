import GraphCounts.DecisionBits

/-! A verifier may read a fixed interval of a longer certificate.
For two disjoint blocks the number of joint successes is the product. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

variable {q r : ℕ → ℕ}

theorem relabel (h : NatPolynomial q) (b : NatPolynomial r)
    (u : Sample r → Sample q) (fst : ∀ z, (u z).1 = z.1)
    (e : (binaryCert b).Easy (fun z => List.ofFn (u z).2)) :
    Preserves (binaryCert h) (binaryCert b) u := by
  have a : (binaryCert b).Easy Sigma.fst := argument (binaryCert b) false
  intro f hf
  refine two_inputs (D := binaryCert h) (u := u) a e id ?_ ?_ hf
  · intro z i
    cases i
    · exact fst z
    · rfl
  · exact ⟨_,.var,fun z => by change scale (u z).1 ≤ scale z.1; rw [fst]⟩

theorem restrict_check (h : NatPolynomial q) (b : NatPolynomial r)
    (m : ∀ n, q n ≤ r n) {P : Sample q → Prop} (t : (binaryCert h).Checks P) :
    (binaryCert b).Checks (fun z => P ⟨z.1,restrictBits (m _) z.2⟩) := by
  let u : Sample r → Sample q := fun z => ⟨z.1,restrictBits (m _) z.2⟩
  have a : (binaryCert b).Easy (fun z => List.ofFn z.2) := argument (binaryCert b) true
  have l := (Preserves.small (first_input b) scale_small).poly h
  have e : (binaryCert b).Easy (fun z => List.ofFn (u z).2) := by
    have w := a.first l (fun z => by rw [List.length_ofFn]; exact m _)
    simpa only [take_bits (m _)] using w
  obtain ⟨f,v,g⟩ := t
  exact ⟨_,Preserves.small (relabel h b u (fun _ => rfl) e) v,fun z => g _⟩

def suffix {m k : ℕ} (w : Fin (m+k) → Bool) : Fin k → Bool :=
  fun i => w (Fin.natAdd m i)

theorem suffix_easy (h : NatPolynomial q) (b : NatPolynomial r) :
    (binaryCert (h.add b)).Easy (fun z => List.ofFn (suffix
      (m := q (scale z.1)) (k := r (scale z.1)) z.2)) := by
  let C := binaryCert (h.add b)
  have a : C.Easy (fun z => List.ofFn z.2) := argument C true
  have s := Preserves.small (first_input (h.add b)) scale_small
  have l := s.poly b
  apply of_checks l
  apply ((a.weaken l).bit (((s.poly h).weaken l).add (index_small l))).congr
  intro z
  have t := Nat.add_lt_add_left z.2.isLt (q (scale z.1.1))
  simp only [List.getElem?_ofFn,dif_pos t,Option.some.injEq]
  rfl

def together {m k : ℕ} (P : (Fin m → Bool) → Prop) (Q : (Fin k → Bool) → Prop)
    (w : Fin (m+k) → Bool) :=
  P (restrictBits (Nat.le_add_right m k) w) ∧ Q (suffix w)

def splitEquiv {m k : ℕ} (P : (Fin m → Bool) → Prop) (Q : (Fin k → Bool) → Prop) :
    {w // together P Q w} ≃ ({u // P u} × {v // Q v}) where
  toFun w := (⟨_,w.property.1⟩,⟨_,w.property.2⟩)
  invFun z := ⟨Fin.append z.1.val z.2.val,by
    have a : restrictBits (Nat.le_add_right m k) (Fin.append z.1.val z.2.val) = z.1.val :=
      funext (fun i => Fin.append_left _ _ i)
    have b : suffix (m := m) (k := k) (Fin.append z.1.val z.2.val) = z.2.val :=
      funext (fun i => Fin.append_right _ _ i)
    rw [together,a,b]
    exact ⟨z.1.property,z.2.property⟩⟩
  left_inv w := by
    apply Subtype.ext
    exact (Fin.appendEquiv m k).apply_symm_apply w.val
  right_inv z := by
    apply Prod.ext
    · exact Subtype.ext (funext (fun i => Fin.append_left _ _ i))
    · exact Subtype.ext (funext (fun i => Fin.append_right _ _ i))

theorem together_count {m k : ℕ} (P : (Fin m → Bool) → Prop) (Q : (Fin k → Bool) → Prop) :
    Nat.card {w // together P Q w} = Nat.card {u // P u} * Nat.card {v // Q v} :=
  (Nat.card_congr (splitEquiv P Q)).trans (Nat.card_prod _ _)

end GraphCounts.Padding
