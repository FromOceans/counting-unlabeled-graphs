import GraphCounts.BitRecovery
import GraphCounts.ScaledComplete

/-! Both directions for the single prescribed bit, with a uniform
polynomial-time computation of the bit position. -/
namespace GraphCounts.BitLayer
open While While.Params Mark.Joint Binary Finset

theorem select_bound (N : ℕ) : select N ≤ (N+1)*(N*N+N) := by
  unfold select
  apply le_trans (b := ∑ _ ∈ range (N+1), (N*N+N))
  · apply sum_le_sum
    intro d _
    split
    · exact Nat.add_le_add ((Nat.sub_le _ _).trans (Mark.choose_bits le_rfl))
        ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    · exact Nat.zero_le _
  · simp

theorem select_small {X : Type} {C : Params X} {n : X → ℕ} (v : C.Small n) :
    C.Small (fun x => select (n x)) := by
  apply Large.small _ (v.succ.mul ((v.mul v).add v)) (fun x => select_bound _)
  unfold select
  apply While.Params.sum v.succ
  have i := index_small v.succ
  have t := v.weaken v.succ
  have b := i.poly base_poly
  have test := (b.le t).and (t.lt (i.succ.poly base_poly))
  exact test.choose (((t.pairs.sub (t.mul i)).add ((t.sub b).div (i.poly span_poly))).large)
    (Large.const _ 0)

theorem selector_tape : TapePoly (fun n => (select n).bits) :=
  (to_stack (select_small (root_poly .var)).large).tape

theorem probe_lt (N : ℕ) : probe N < 2 := Nat.mod_lt _ (by decide)

theorem probe_iff_graph :
    TapePoly (fun n => (probe n).bits) ↔ GraphTapePoly := by
  have v : root.Small (fun n => n) := root_poly .var
  constructor
  · intro h
    have g : root.Reads (fun _ => probe) := by
      intro Y D u w j b
      exact b.apply_word h.stack
    exact (to_stack (from_bits v g (fun _ _ _ => rfl))).tape
  · intro h
    have b : root.Large pairsCount := v.apply_word (scaled_iff.mpr h).stack
    exact (to_stack ((b.div (Large.shift (select_small v))).mod (Large.const _ 2))).tape

noncomputable def answers (k : ℕ) :=
  List.ofFn (fun i : Fin k => decide (probe i.val = 1))

theorem answers_length (k : ℕ) : (answers k).length = k := by simp [answers]

noncomputable def bitSupply {q : ℕ → ℕ} (p : NatPolynomial q) : Supply :=
  ⟨fun n => answers (q n),q,p,fun _ => (answers_length _).le⟩

theorem bit_reads {q : ℕ → ℕ} (p : NatPolynomial q) :
    (bitSupply p).ctx.Reads (fun n => restrictTo probe (q n)) := by
  intro Y D t w i b
  have input : D.Easy (fun y => answers (q (t y))) := w (argument (bitSupply p).ctx true)
  have e := (input.bit b).choose (Large.const _ 1) (Large.const _ 0)
  convert e using 1
  funext y
  have h := probe_lt (i y)
  by_cases u : i y < q (t y)
  · by_cases z : probe (i y) = 1
    · simp [answers,restrictTo,u,z]
    · simp [answers,restrictTo,u,show probe (i y) = 0 by omega]
  · simp [answers,restrictTo,u]

end GraphCounts.BitLayer
