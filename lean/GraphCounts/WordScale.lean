import GraphCounts.TwoWords

/-! Length, bounded word reconstruction and unary doubling.
The exponential bound is used only when the size measure allows it. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Call
variable {X : Type} {C : Params X} {w : X → Word} {k : X → ℕ}

theorem measure_word (x : Word) (n : ℕ) :
    Exec (copying (fun _ : Unit => none)) (Space.inputs Unit x (unary n))
      (Space.inputs Unit [] (unary (n+x.length))) (2*x.length+1) := by
  induction x generalizing n with
  | nil => exact Exec.stop rfl
  | cons a x ih =>
    rw [List.length_cons,show n+(x.length+1) = n+1+x.length by omega,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    refine Exec.more rfl (Exec.act _ _) ?_
    convert ih (n+1) using 1
    funext i
    rcases i with (b|i)
    · cases b <;> rfl
    · rfl

theorem Easy.width (h : C.Easy w) : C.Small (fun z => (w z).length) := by
  obtain ⟨r,p,e⟩ := h.length
  apply h.combine (Params.const C []) (copying (fun _ : Unit => none)) (.inl true)
    (((NatPolynomial.const 2).mul p).add (.const 1))
  intro z
  have t := measure_word (w z) 0
  rw [Nat.zero_add] at t
  exact ⟨_,t.within.weaken (Nat.add_le_add (Nat.mul_le_mul_left 2 (e z)) le_rfl),rfl⟩

theorem singles {n : ℕ} (b : Fin n → Bool) :
    Batch.chunks (fun i => [b i]) = List.ofFn b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Batch.chunks_succ,ih,List.ofFn_succ' b,List.concat_eq_append]

theorem of_checks (a : C.Small k) (b : ∀ z, Fin (k z) → Bool)
    (e : (extend a).Checks (fun z => b z.1 z.2 = true)) :
    C.Easy (fun z => List.ofFn (b z)) := by
  obtain ⟨f,u,t⟩ := e
  have h : (extend a).Easy (fun z => [b z.1 z.2]) := by
    convert u.large.branch (Params.const _ [true]) (Params.const _ [false]) using 1
    funext z
    simp only [t]
    cases b z.1 z.2 <;> simp
  simpa only [singles] using concat a h

theorem Easy.first (h : C.Easy w) (a : C.Small k) (l : ∀ z, k z ≤ (w z).length) :
    C.Easy (fun z => (w z).take (k z)) := by
  let b := fun z (i : Fin (k z)) => (w z)[i.val]'(i.isLt.trans_le (l z))
  have e : (extend a).Checks (fun z => b z.1 z.2 = true) := by
    apply ((h.weaken a).bit (index_small a)).congr
    intro z
    simp [b,List.getElem?_eq_getElem (z.2.isLt.trans_le (l z.1))]
  convert of_checks a b e using 1
  funext z
  apply List.ext_getElem
  · simp [l]
  · intro i hi hj
    simp [b]

theorem Small.twicePow (a : C.Small k) (h : C.Bound (fun z => 2^k z)) :
    C.Small (fun z => 2^k z) := by
  let f := fun (_ : X) t => unary (2^t-1)
  have e : FitsLoop a f := by
    obtain ⟨r,hr,v⟩ := h
    refine ⟨r,hr,fun z => ?_⟩
    simp only [f,unary,List.length_replicate]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by decide)
      (show clockIndex z ≤ k z.1 from Nat.sub_le _ _)).trans (v z.1))
  have g : C.Small (fun z => 2^k z - 1) := by
    apply iterate_word a e (by intro; rfl)
    have m : (stateCtx a e).Small (fun z => 2^clockIndex z - 1) := argument (stateCtx a e) none
    change (stateCtx a e).Small (fun z => 2^(clockIndex z+1)-1)
    convert (m.add m).add (Small.const _ 1) using 1
    funext z
    rw [pow_succ]
    have := Nat.two_pow_pos (clockIndex z)
    omega
  convert g.add (Small.const _ 1) using 1
  funext z
  exact (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm

end GraphCounts.While.Params
