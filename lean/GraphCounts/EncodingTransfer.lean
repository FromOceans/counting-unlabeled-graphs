import GraphCounts.UnaryReindex

/-! Pointwise correspondences for arbitrary unary functions and
languages. No graph-counting hypothesis enters these transfers. -/
namespace GraphCounts.WordTape
open While While.Params Binary Padding BitLayer

theorem function_transfer (f : ℕ → ℕ) :
    FunctionE (fun x => f (value x)) ↔ UnaryFP f :=
  (function_iff _).trans (binary_iff f)

theorem counting_transfer (f : ℕ → ℕ) :
    CountingE (fun x => f (value x)) ↔ UnaryCounting f :=
  (counting_iff _).trans (binary_counting_iff f)

theorem decision_transfer (L : ℕ → Prop) :
    DecisionE (fun x => L (value x)) ↔ UnaryP L :=
  (decision_iff _).trans (binary_det_iff L)

theorem exists_transfer (L : ℕ → Prop) :
    ExistsE (fun x => L (value x)) ↔ UnaryLanguage L :=
  (exists_iff _).trans (binary_nondet_iff L)

theorem half_transfer (L : ℕ → Prop) :
    HalfE (fun x => L (value x)) ↔ UnaryMP L := by
  rw [half_iff,middle_eq_bit,binary_bit_iff]

theorem unary_p_np {L : ℕ → Prop} (h : UnaryP L) : UnaryLanguage L :=
  (exists_transfer L).mp (decision_exists ((decision_transfer L).mpr h))

theorem unary_np_mp {L : ℕ → Prop} (h : UnaryLanguage L) : UnaryMP L :=
  (half_transfer L).mp (vote_half (exists_vote ((exists_transfer L).mpr h)))

theorem unary_collapse : UnaryP = UnaryLanguage ↔ DecisionE = ExistsE := by
  constructor
  · intro u
    funext L
    refine propext ⟨decision_exists,fun v => ?_⟩
    obtain ⟨f,t,e⟩ := nondet_count ((exists_iff L).mp v)
    have p : UnaryLanguage (fun n => L (unpack n)) :=
      (language_iff _).mpr ⟨_,unary_pad t,fun _ => e _⟩
    rw [← u,unary_decision] at p
    obtain ⟨g,b,a⟩ := p
    have q : input.Small (fun x => g (code x)) := code_small.apply_word (to_stack b)
    exact (decision_iff L).mpr ⟨_,q,fun x => by simpa only [unpack_code] using a (code x)⟩
  · intro h
    funext L
    rw [← propext (decision_transfer L),← propext (exists_transfer L),h]

theorem unary_counting_collapse : UnaryFP = UnaryCounting ↔ FunctionE = CountingE := by
  constructor
  · intro u
    funext f
    apply propext
    rw [function_iff,counting_iff]
    refine ⟨fe_sharpE,fun h => ?_⟩
    have v := unary_pad h
    rw [← u] at v
    exact unpad v
  · intro h
    funext f
    rw [← propext (function_transfer f),← propext (counting_transfer f),h]

end GraphCounts.WordTape
