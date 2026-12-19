import GraphCounts.FamilyArithmetic

/-! Polynomial-time indexed sums and products, and use of any
unary-input polynomial-time subroutine at a computed argument. -/
namespace GraphCounts.While.Params
open Binary Arithmetic Mark.Joint Call Finset
variable {X : Type} {C : Params X} {n : X → ℕ}

theorem Small.apply_word {g : ℕ → Word} (b : C.Small n) (h : StackPoly g) :
    C.Easy (fun z => g (n z)) := by
  obtain ⟨I,_,p,src,o,T,hT,e⟩ := h
  obtain ⟨r,hr,u⟩ := b.bound
  have v : C.Easy (fun z => (g (n z)).reverse) := by
    apply Easy.combine b (Params.const _ []) (invoke p src o) (.inl true)
      ((((NatPolynomial.const 6).mul hr).add ((NatPolynomial.const 3).mul (hT.comp hr))).add
        (.const 6))
    intro z
    have eq : Space.inputs I (unary (n z)) [] = frame (unary (n z)) [] (blank I) := by
      funext i; rcases i with (i|i)
      · cases i <;> rfl
      · rfl
    rw [eq]
    have a := u z
    have c := Decode.Row.poly_mono hT a
    refine ⟨_,(invoke_exec e (n z)).weaken ?_,rfl⟩
    dsimp only
    omega
  simpa only [List.reverse_reverse] using v.reverse

theorem sum_eq (n : ℕ) (f : ℕ → ℕ) :
    (List.ofFn (fun i : Fin n => f i.val)).foldl Op.add.eval 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,sum_range_succ]
    change (List.ofFn (fun i : Fin n => f i.val)).foldl Op.add.eval 0 + f n = _
    rw [ih]

theorem prod_eq (n : ℕ) (f : ℕ → ℕ) :
    (List.ofFn (fun i : Fin n => f i.val)).foldl Op.mul.eval 1 = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,prod_range_succ]
    change (List.ofFn (fun i : Fin n => f i.val)).foldl Op.mul.eval 1 * f n = _
    rw [ih]

theorem sum (a : C.Small n) (f : X → ℕ → ℕ)
    (b : (extend a).Large (fun z => f z.1 z.2.val)) :
    C.Large (fun x => ∑ i ∈ range (n x), f x i) := by
  have e := fold a b (Large.const C 0) .add
  simpa only [terms,sum_eq] using e

theorem product (a : C.Small n) (f : X → ℕ → ℕ)
    (b : (extend a).Large (fun z => f z.1 z.2.val)) :
    C.Large (fun x => ∏ i ∈ range (n x), f x i) := by
  have e := fold a b (Large.const C 1) .mul
  simpa only [terms,prod_eq] using e

end GraphCounts.While.Params
