import GraphCounts.ProbeMachine

/-! The oracle is a single unary language. Its answer at order N is one
fixed bit of the number of labelled graph-automorphism pairs on N
vertices. The bit position is computable from N alone. -/
namespace GraphCounts.BitLayer
open While While.Params Binary Mark.Joint

def limit (n : ℕ) := base (n+1)

theorem limit_poly : NatPolynomial limit :=
  base_poly.comp (NatPolynomial.var.add (.const 1))

theorem enough {n k : ℕ} (h : n ≤ k) {N : ℕ} (u : required n N) :
    restrictTo probe (limit k) N = probe N :=
  if_pos ((required_lt u).trans_le (base_mono.monotone (Nat.succ_le_succ h)))

theorem quartic_tape :
    AnswerTape (fun n => answers (64*(n+2)^2 + 2*(n+1)^4)) (fun n => (a n).bits) := by
  let S := bitSupply limit_poly
  have v : S.ctx.Small (fun n => n) := argument S.ctx false
  exact S.tape (from_bits v (bit_reads limit_poly) (fun _ _ => enough le_rfl))

theorem as_graph_table {q : ℕ → ℕ} (h : NatPolynomial q) :
    (bitSupply (limit_poly.comp h)).ctx.Reads (fun n => clipped (q n)) := by
  intro Y D t w i b
  have r := Preserves.small (bitSupply (limit_poly.comp h)).preserves (root_poly h)
  have k : D.Small (fun y => q (t y)) := w.small r
  have m : D.Small (fun y => min (i y) (q (t y))) := by
    convert b.sub (b.sub k) using 1
    funext y
    omega
  have g := (bit_reads (limit_poly.comp h)).pull w
  have z := from_bits m g (fun _ _ => enough (min_le_right _ _))
  convert (b.lt k).choose z (Large.const D 0) using 1
  funext y
  by_cases e : i y < q (t y)
  · simp [clipped,e,min_eq_left e.le]
  · simp [clipped,e]

def BitTruthTable (output : ℕ → Word) :=
  ∃ q : ℕ → ℕ, NatPolynomial q ∧ TapePoly (fun n => Prefix.packed Call.unary (q n)) ∧
    (∀ n, (answers (q n)).length = q n) ∧ AnswerTape (fun n => answers (q n)) output

theorem to_bits {q : ℕ → ℕ} (p : NatPolynomial q) {f : ℕ → Word}
    (h : (bitSupply p).ctx.Easy f) : BitTruthTable f :=
  ⟨q,p,(StackPoly.unary_input.prefix.comp p).tape,fun _ => answers_length _,(bitSupply p).tape h⟩

theorem graph_bit_table : BitTruthTable (fun n => (a n).bits) :=
  ⟨limit,limit_poly,(StackPoly.unary_input.prefix.comp limit_poly).tape,
    fun _ => answers_length _,quartic_tape⟩

theorem unary_bit_table {f : ℕ → ℕ} (h : UnaryCounting f) :
    BitTruthTable (fun n => (f n).bits) := by
  obtain ⟨A,Q,a₀,q₀,V,rfl⟩ := h
  let p := limit_poly.comp V.queries_poly
  exact to_bits p (V.prefix_reduce (bitSupply p).preserves (as_graph_table V.queries_poly))

theorem language_bit_table {L : ℕ → Prop} (h : UnaryLanguage L) :
    ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ BitTruthTable (fun n => [b n]) := by
  obtain ⟨f,⟨A,Q,a₀,q₀,V,rfl⟩,e⟩ := (language_iff L).mp h
  let p := limit_poly.comp V.queries_poly
  have g := V.prefix_reduce (bitSupply p).preserves (as_graph_table V.queries_poly)
  refine ⟨fun n => decide (0 < V.witnesses n),fun n => decide_eq_true_iff.trans (e n).symm,
    to_bits p ?_⟩
  convert g.branch (Params.const _ [true]) (Params.const _ [false]) using 1
  funext n
  split <;> simp_all

end GraphCounts.BitLayer
