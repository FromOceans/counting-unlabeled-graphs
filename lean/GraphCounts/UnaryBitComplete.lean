import GraphCounts.BitTruthTable

/-! Unary bit languages. The index is computed on unary input, with
unary output, so both its value and its running time are polynomial.
The distinguished language is the prescribed bit of the pair count. -/
namespace GraphCounts.BitLayer
open While While.Params Mark.Joint Binary

def UnaryMP (L : ℕ → Prop) :=
  ∃ f j : ℕ → ℕ, UnaryCounting f ∧ TapePoly (fun n => Call.unary (j n)) ∧
    ∀ n, L n ↔ bit (f n) (j n) = 1

def probeLanguage (n : ℕ) := probe n = 1

theorem probe_member : UnaryMP probeLanguage :=
  ⟨pairsCount,select,pairs_complete.1,(to_stack (select_small (root_poly .var))).tape,
    fun _ => Iff.rfl⟩

theorem probe_answers (k : ℕ) (i : Fin k) :
    (answers k)[i.val]? = some true ↔ probeLanguage i.val := by
  simp [answers,probeLanguage]

theorem unary_mp_reduction {L : ℕ → Prop} (h : UnaryMP L) :
    ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ BitTruthTable (fun n => [b n]) := by
  obtain ⟨f,j,⟨A,Q,a₀,q₀,V,rfl⟩,t,e⟩ := h
  let p := limit_poly.comp V.queries_poly
  let u := bitSupply p
  have g := V.prefix_reduce u.preserves (as_graph_table V.queries_poly)
  have i : u.ctx.Small j :=
    Small.apply_word (n := id) (argument u.ctx false) t.stack
  have r : u.ctx.Large (fun n => bit (V.witnesses n) (j n)) :=
    (g.div (Large.shift i)).mod (Large.const _ 2)
  have eq (n : ℕ) : 0 < bit (V.witnesses n) (j n) ↔ L n := by
    rw [e,bit]
    omega
  refine ⟨fun n => decide (0 < bit (V.witnesses n) (j n)),
    fun n => decide_eq_true_iff.trans (eq n),to_bits p ?_⟩
  convert r.branch (Params.const _ [true]) (Params.const _ [false]) using 1
  funext n
  split <;> rename_i h₀ <;> simp [h₀]

theorem probe_complete :
    UnaryMP probeLanguage ∧
    ∀ L, UnaryMP L → ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ BitTruthTable (fun n => [b n]) :=
  ⟨probe_member,fun _ => unary_mp_reduction⟩

end GraphCounts.BitLayer
