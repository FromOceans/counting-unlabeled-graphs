import GraphCounts.TaggedWitness

/-! Compare a witness count with a positive, uniformly computable
threshold. Weak majority includes ties, even at the endpoints. -/
namespace GraphCounts.Padding
open While While.Params Binary BitLayer Mark.Joint

noncomputable def number {q : ℕ → ℕ} (P : Sample q → Prop) (x : Word) :=
  Nat.card {w : Fin (q (scale x)) → Bool // P ⟨x,w⟩}

def ThresholdE (L : Word → Prop) :=
  ∃ (q : ℕ → ℕ) (b : NatPolynomial q) (P : Sample q → Prop) (t : Word → ℕ),
    (binaryCert b).Checks P ∧ FE t ∧ (∀ x, 0 < t x ∧ t x ≤ 2^q (scale x)) ∧
    ∀ x, L x ↔ t x ≤ number P x

def MajorityE (L : Word → Prop) :=
  ∃ (q : ℕ → ℕ) (b : NatPolynomial q) (P : Sample q → Prop),
    (binaryCert b).Checks P ∧ ∀ x, L x ↔ 2^q (scale x) ≤ 2 * number P x

variable {q : ℕ → ℕ} {L : Word → Prop}

theorem number_le (P : Sample q → Prop) (x : Word) : number P x ≤ 2^q (scale x) := by
  classical
  unfold number
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by simp)

theorem nondet_threshold (u : NondetE L) : ThresholdE L := by
  obtain ⟨q,b,P,t,e⟩ := u
  refine ⟨q,b,P,fun _ => 1,t,Large.const input 1,fun _ => ⟨Nat.zero_lt_one,Nat.two_pow_pos _⟩,?_⟩
  intro x
  change L x ↔ 0 < number P x
  rw [e,number,Nat.card_pos_iff]
  simp
  intros
  infer_instance

theorem majority_threshold (h : MajorityE L) : ThresholdE L := by
  obtain ⟨q,b,P,v,e⟩ := h
  have t := ((Large.shift (scale_small.poly b)).add (Large.const input 1)).div (Large.const input 2)
  refine ⟨q,b,P,_,v,t,fun x => ?_,fun x => ?_⟩
  · have := Nat.two_pow_pos (q (scale x))
    omega
  · rw [e]
    omega

theorem threshold_majority (h : ThresholdE L) : MajorityE L := by
  obtain ⟨q,b,P,t,v,u,c,e⟩ := h
  have w : input.Large t := u
  have d := (Large.shift (scale_small.poly b)).sub w
  let Q : Sample q → Prop := fun z => value (List.ofFn z.2) < 2^q (scale z.1) - t z.1
  have r : (binaryCert b).Checks Q :=
    test_rank (Preserves.large (first_input b) d) (argument (binaryCert b) true)
  refine ⟨_,_,_,test_tagged b v r,fun x => ?_⟩
  have m : number (eitherTest P Q) x = number P x + (2^q (scale x) - t x) := by
    have g := tagged_count (fun w => P ⟨x,w⟩) (fun w => Q ⟨x,w⟩)
    exact g.trans (congrArg (_ + ·) (rank_count (Nat.sub_le (2^q (scale x)) (t x))))
  rw [e,m,pow_succ]
  have := (c x).2
  omega

theorem threshold_eq_majority : ThresholdE = MajorityE :=
  funext fun _ => propext ⟨threshold_majority,majority_threshold⟩

theorem threshold_bit (m t k : ℕ) (a : m ≤ 2^k) (b : 0 < t) (c : t ≤ 2^k) :
    t ≤ m ↔ bit (m + (2^k - t)) k = 1 := by
  unfold bit
  by_cases e : t ≤ m
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    simp [e]
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [e]

theorem threshold_in_bit (h : ThresholdE L) : BitE L := by
  obtain ⟨q,b,P,t,v,u,c,e⟩ := h
  have w : input.Large t := u
  have d := (Large.shift (scale_small.poly b)).sub w
  have y := shift_count b v d (fun _ => Nat.sub_le _ _)
  exact ⟨_,_,y,scale_small.poly b,fun x => (e x).trans
    (threshold_bit _ _ _ (number_le P x) (c x).1 (c x).2)⟩

theorem nondet_middle (h : NondetE L) : MiddleE L :=
  bit_in_middle (threshold_in_bit (nondet_threshold h))

theorem majority_middle (h : MajorityE L) : MiddleE L :=
  bit_in_middle (threshold_in_bit (majority_threshold h))

theorem majority_hardness (h : DetE ≠ MajorityE) : ¬ GraphTapePoly := by
  intro g
  apply h
  funext P
  apply propext
  constructor
  · exact fun a => threshold_majority (nondet_threshold (det_nondet a))
  · intro a
    rw [graph_iff_middle.mp g]
    exact majority_middle a

theorem ne_implies_majority_separation (h : DetE ≠ NondetE) : DetE ≠ MajorityE := by
  intro e
  apply h
  funext P
  refine propext ⟨det_nondet,fun a => ?_⟩
  rw [e]
  exact threshold_majority (nondet_threshold a)

theorem majority_implies_middle_separation (h : DetE ≠ MajorityE) : DetE ≠ MiddleE :=
  middle_hardness_iff.mp (majority_hardness h)

end GraphCounts.Padding
