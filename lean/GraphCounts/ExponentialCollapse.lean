import GraphCounts.PaddedCertificate

/-! Padding consequences for finite-stack exponential time. The input
is a word, and the scale is a time measure only. The machine has to
construct the unary code itself. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

theorem unpad {f : Word → ℕ} (h : TapePoly (fun n => (f (unpack n)).bits)) : FE f := by
  have v := code_small.apply_word h.stack
  simpa only [unpack_code] using v

theorem graph_implies_sharpE (g : GraphTapePoly) {f : Word → ℕ} (h : SharpE f) : FE f :=
  unpad (graph_implies_counting g (unary_pad h))

theorem nondet_count {L : Word → Prop} (h : NondetE L) :
    ∃ f : Word → ℕ, SharpE f ∧ ∀ x, L x ↔ 0 < f x := by
  obtain ⟨q,b,P,v,e⟩ := h
  refine ⟨fun x => Nat.card {w : Fin (q (scale x)) → Bool // P ⟨x,w⟩},
    ⟨q,b,P,v,fun _ => rfl⟩,fun x => ?_⟩
  rw [e,Nat.card_pos_iff]
  simp
  intros
  infer_instance

theorem det_nondet {L : Word → Prop} (h : DetE L) : NondetE L := by
  let C := binaryCert (NatPolynomial.const 0)
  have v : Preserves input C Sigma.fst := by
    intro f b
    have e : C.Easy Sigma.fst := argument C false
    exact two_inputs (D := input) (u := Sigma.fst) e e (fun _ => false)
      (fun _ _ => rfl) ⟨_,.var,fun _ => le_rfl⟩ b
  obtain ⟨f,b,t⟩ := h
  refine ⟨_,NatPolynomial.const 0,fun z => L z.1,⟨_,v.small b,fun z => t _⟩,fun x => ?_⟩
  exact ⟨fun g => ⟨fun _ => false,g⟩,fun ⟨_,g⟩ => g⟩

theorem graph_implies_detE (g : GraphTapePoly) {L : Word → Prop} (h : NondetE L) :
    DetE L := by
  obtain ⟨f,b,e⟩ := nondet_count h
  have r : input.Large f := graph_implies_sharpE g b
  have m := Large.const input 1
  have v := (m.sub (m.sub r)).small (Small.const input 1) (fun _ => Nat.sub_le _ _)
  exact ⟨_,v,fun x => by rw [e]; omega⟩

theorem graph_implies_E_eq_NE (g : GraphTapePoly) : DetE = NondetE :=
  funext fun _ => propext ⟨det_nondet,graph_implies_detE g⟩

theorem exponential_hardness (h : DetE ≠ NondetE) : ¬ GraphTapePoly :=
  fun g => h (graph_implies_E_eq_NE g)

theorem exponential_counting_hardness {f : Word → ℕ} (h : SharpE f) (b : ¬ FE f) :
    ¬ GraphTapePoly := fun g => b (graph_implies_sharpE g h)

end GraphCounts.Padding
