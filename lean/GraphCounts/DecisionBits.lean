import GraphCounts.RankWitness

/-! A decision formulation of the counting collapse. Each language
uses one uniformly specified bit of one witness count. -/
namespace GraphCounts.Padding
open While While.Params Binary BitLayer

def UnaryP (L : ℕ → Prop) :=
  ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ TapePoly (fun n => [b n])

def BitE (L : Word → Prop) :=
  ∃ f j : Word → ℕ, SharpE f ∧ input.Small j ∧ ∀ x, L x ↔ bit (f x) (j x) = 1

theorem unary_decision (L : ℕ → Prop) : UnaryP L ↔ root.Checks L := by
  constructor
  · rintro ⟨b,h,t⟩
    have u : root.Easy (fun n => [b n]) :=
      Small.apply_word (n := id) (root_poly .var) t.stack
    exact (u.bit (Small.const root 0)).congr (fun n => by simp [h])
  · rintro ⟨f,t,h⟩
    refine ⟨fun n => decide (0 < f n),fun n => decide_eq_true_iff.trans (h n),?_⟩
    have u := t.large.branch (Params.const root [true]) (Params.const root [false])
    convert (to_stack u).tape using 1
    funext n
    split <;> rename_i h₀ <;> simp [h₀]

variable {X : Type} {C : Params X} {L : X → Prop} {f j : X → ℕ}

theorem test_bit (a : C.Large f) (b : C.Small j) :
    C.Checks (fun x => bit (f x) (j x) = 1) := by
  have v : C.Large (fun x => bit (f x) (j x)) :=
    (a.div (Large.shift b)).mod (Large.const C 2)
  exact ((Large.const C 1).le v).congr (fun x => by unfold bit; omega)

theorem of_test (t : C.Checks L) (h : ∀ x, L x ↔ f x = 1) (b : ∀ x, f x < 2) :
    C.Large f := by
  classical
  convert t.choose (Large.const C 1) (Large.const C 0) using 1
  funext x
  rw [h]
  have := b x
  split <;> omega

theorem characteristic (t : C.Checks L) :
    ∃ g : X → ℕ, C.Large g ∧ ∀ x, L x ↔ bit (g x) 0 = 1 := by
  classical
  refine ⟨_,t.choose (Large.const C 1) (Large.const C 0),fun x => ?_⟩
  by_cases h : L x <;> simp [bit,h]

theorem unary_inclusion {P : ℕ → Prop} (h : UnaryP P) : UnaryMP P := by
  obtain ⟨f,t,e⟩ := characteristic ((unary_decision P).mp h)
  exact ⟨f,fun _ => 0,fp_counting (to_stack t).tape,(to_stack (Small.const root 0)).tape,e⟩

theorem det_inclusion {P : Word → Prop} (h : DetE P) : BitE P := by
  obtain ⟨f,t,e⟩ := characteristic h
  exact ⟨f,fun _ => 0,fe_sharpE t,Small.const input 0,e⟩

theorem graph_iff_probe_decision : GraphTapePoly ↔ UnaryP probeLanguage := by
  rw [unary_decision,← probe_iff_graph]
  have n : root.Small id := root_poly .var
  constructor
  · intro h
    have a : root.Large probe := n.apply_word h.stack
    exact ((Large.const _ 1).le a).congr (fun x => by
      have := probe_lt x
      unfold probeLanguage
      omega)
  · intro h
    exact (to_stack (of_test h (fun _ => Iff.rfl) probe_lt)).tape

theorem graph_iff_unary_MP : GraphTapePoly ↔ UnaryP = UnaryMP := by
  constructor
  · intro g
    funext P
    refine propext ⟨unary_inclusion,?_⟩
    rintro ⟨f,j,h,t,e⟩
    have n : root.Small id := root_poly .var
    have a : root.Large f := n.apply_word (graph_implies_counting g h).stack
    have b : root.Small j := n.apply_word t.stack
    exact (unary_decision _).mpr ((test_bit a b).congr (fun x => (e x).symm))
  · intro h
    exact graph_iff_probe_decision.mpr (h.symm ▸ probe_member)

def binaryProbe (x : Word) := probeLanguage (value x)

theorem binary_probe_member : BitE binaryProbe :=
  ⟨binaryPairs,_,pairs_sharpE,select_small value_small,fun _ => Iff.rfl⟩

theorem graph_iff_binary_probe : GraphTapePoly ↔ DetE binaryProbe := by
  constructor
  · intro g
    exact test_bit (graph_implies_sharpE g pairs_sharpE) (select_small value_small)
  · intro h
    apply graph_iff_probe_decision.mpr
    apply (unary_decision _).mpr
    obtain ⟨f,v,e⟩ := h
    exact ⟨_,bits_input.small v,fun n => by simpa only [binaryProbe,of_nat] using e n.bits⟩

theorem graph_iff_BitE : GraphTapePoly ↔ DetE = BitE := by
  constructor
  · intro g
    funext P
    refine propext ⟨det_inclusion,?_⟩
    rintro ⟨f,j,h,t,e⟩
    exact (test_bit (graph_implies_sharpE g h) t).congr (fun x => (e x).symm)
  · intro h
    apply graph_iff_binary_probe.mpr
    rw [h]
    exact binary_probe_member

theorem decision_counting_iff : DetE = BitE ↔ FE = SharpE :=
  graph_iff_BitE.symm.trans graph_iff_FE_eq_SharpE

end GraphCounts.Padding
