import GraphCounts.MiddleBit

/-! A final tag bit selects between two predicates on the same
certificate space. The two branches give a disjoint sum. -/
namespace GraphCounts.Padding
open While While.Params Binary BitLayer Mark.Joint

def tagSum {X : Type} (P Q : X → Prop) :
    {z : Bool × X // if z.1 then Q z.2 else P z.2} ≃ ({x // P x} ⊕ {x // Q x}) where
  toFun
    | ⟨⟨false,x⟩,h⟩ => .inl ⟨x,h⟩
    | ⟨⟨true,x⟩,h⟩ => .inr ⟨x,h⟩
  invFun
    | .inl x => ⟨⟨false,x.val⟩,x.property⟩
    | .inr x => ⟨⟨true,x.val⟩,x.property⟩
  left_inv z := by rcases z with ⟨⟨_|_,_⟩,_⟩ <;> rfl
  right_inv z := by cases z <;> rfl

def tagged {k : ℕ} (P Q : (Fin k → Bool) → Prop) (w : Fin (k+1) → Bool) :=
  if w (Fin.last k) then Q (Fin.init w) else P (Fin.init w)

theorem tagged_count {k : ℕ} (P Q : (Fin k → Bool) → Prop) :
    Nat.card {w // tagged P Q w} = Nat.card {u // P u} + Nat.card {v // Q v} := by
  have e : {w // tagged P Q w} ≃ {z : Bool × (Fin k → Bool) // if z.1 then Q z.2 else P z.2} :=
    (Fin.snocEquiv (n := k) (fun _ => Bool)).symm.subtypeEquiv (fun _ => Iff.rfl)
  exact (Nat.card_congr (e.trans (tagSum P Q))).trans Nat.card_sum

variable {q : ℕ → ℕ}

def eitherTest (P Q : Sample q → Prop) (z : Sample (fun n => q n + 1)) :=
  tagged (fun w => P ⟨z.1,w⟩) (fun w => Q ⟨z.1,w⟩) z.2

theorem test_tagged (b : NatPolynomial q) {P Q : Sample q → Prop}
    (a : (binaryCert b).Checks P) (c : (binaryCert b).Checks Q) :
    (binaryCert (b.add (.const 1))).Checks (eitherTest P Q) := by
  let d := b.add (.const 1)
  let C := binaryCert d
  have h : C.Easy (fun z => List.ofFn z.2) := argument C true
  have i := (Preserves.small (first_input d) scale_small).poly b
  have e : C.Checks (fun z => z.2 (Fin.last (q (scale z.1))) = true) := by
    apply (h.bit i).congr
    intro z
    simp only [List.getElem?_ofFn,dif_pos (Nat.lt_succ_self _),Option.some.injEq]
    rfl
  have p := restrict_check b d (fun _ => Nat.le_succ _) a
  have u := restrict_check b d (fun _ => Nat.le_succ _) c
  apply ((e.not.and p).or (e.and u)).congr
  intro z
  unfold eitherTest tagged
  cases z.2 (Fin.last (q (scale z.1))) <;> simp <;> rfl

theorem add_counts (b : NatPolynomial q) {P Q : Sample q → Prop}
    (a : (binaryCert b).Checks P) (c : (binaryCert b).Checks Q) :
    SharpE (fun x => Nat.card {u : Fin (q (scale x)) → Bool // P ⟨x,u⟩} +
      Nat.card {v : Fin (q (scale x)) → Bool // Q ⟨x,v⟩}) := by
  refine ⟨_,_,_,test_tagged b a c,fun x => ?_⟩
  exact (tagged_count (fun w => P ⟨x,w⟩) (fun w => Q ⟨x,w⟩)).symm

theorem shift_count (b : NatPolynomial q) {P : Sample q → Prop} (a : (binaryCert b).Checks P)
    {f : Word → ℕ} (v : FE f) (t : ∀ x, f x ≤ 2^q (scale x)) :
    SharpE (fun x => Nat.card {u : Fin (q (scale x)) → Bool // P ⟨x,u⟩} + f x) := by
  have u := Preserves.large (first_input b) v
  have w : (binaryCert b).Easy (fun z => List.ofFn z.2) := argument (binaryCert b) true
  convert add_counts b a (test_rank u w) using 1
  funext x
  exact congrArg (_ + ·) (rank_count (t x)).symm

end GraphCounts.Padding
