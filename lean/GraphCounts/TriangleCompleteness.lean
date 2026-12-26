import GraphCounts.TriangleMachine

/-! A truth-table reduction that lists each triangular probe exactly
once, with one answer bit per ticket and no queries in the gaps. -/
namespace GraphCounts.BitLayer.Triangle
open While While.Params Binary Mark.Joint

def bound (n : ℕ) := total (n+1)
def language (n : ℕ) := query n = 1
noncomputable def replies (k : ℕ) :=
  List.ofFn (fun i : Fin k => decide (answer i.val = 1))

theorem reply_length (k : ℕ) : (replies k).length = k := by simp [replies]

theorem reply_budget (n : ℕ) :
    24*(replies (bound n)).length ≤ (n+1)^4 +
      40*((2*(n+1)).size+1)*(n+1)^3 := by
  rw [reply_length]
  exact budget (n+1)

theorem enough {n k N : ℕ} (h : n ≤ k) (u : N < total (n+1)) :
    restrictTo answer (bound k) N = answer N :=
  if_pos (u.trans_le (total_mono (Nat.succ_le_succ h)))

theorem bound_le (n : ℕ) : bound n ≤ limit n :=
  (((comparison _).1.trans (comparison _).2).trans (Nat.le_add_left _ _)).trans (Taper.first_hi _)

variable {q : ℕ → ℕ}

noncomputable def feed (p : NatPolynomial q) : Supply :=
  ⟨fun n => replies (bound (q n)),_,limit_poly.comp p,fun n => by
    rw [reply_length]
    exact bound_le _⟩

theorem reads (p : NatPolynomial q) :
    (feed p).ctx.Reads (fun n => restrictTo answer (bound (q n))) := by
  intro Y D t w i b
  have input : D.Easy (fun y => replies (bound (q (t y)))) := w (argument (feed p).ctx true)
  have e := (input.bit b).choose (Large.const _ 1) (Large.const _ 0)
  convert e using 1
  funext y
  have h : answer (i y) < 2 := Nat.mod_lt _ (by decide)
  by_cases u : i y < bound (q (t y))
  · by_cases z : answer (i y) = 1
    · simp [replies,restrictTo,u,z]
    · simp [replies,restrictTo,u,show answer (i y) = 0 by omega]
  · simp [replies,restrictTo,u]

theorem as_graph (p : NatPolynomial q) : (feed p).ctx.Reads (fun n => clipped (q n)) := by
  intro Y D t w i b
  have r := Preserves.small (feed p).preserves (root_poly p)
  have k : D.Small (fun y => q (t y)) := w.small r
  have m : D.Small (fun y => min (i y) (q (t y))) := by
    convert b.sub (b.sub k) using 1
    funext y
    omega
  have z := from_queries m ((reads p).pull w) (fun _ _ => enough (min_le_right _ _))
  convert (b.lt k).choose z (Large.const D 0) using 1
  funext y
  by_cases e : i y < q (t y)
  · simp [clipped,e,min_eq_left e.le]
  · simp [clipped,e]

def Table (q : ℕ → ℕ) (output : ℕ → Word) :=
  TapePoly (fun n => Prefix.packed (fun k => Call.unary (orderAt k)) (bound (q n))) ∧
    (∀ n, (replies (bound (q n))).length = bound (q n)) ∧
    AnswerTape (fun n => replies (bound (q n))) output

theorem to_table (p : NatPolynomial q) {f : ℕ → Word} (h : (feed p).ctx.Easy f) :
    Table q f := by
  have w : StackPoly (fun k => Call.unary (orderAt k)) := to_stack (order_small (root_poly .var))
  have r := (total_small (root_poly p).succ).apply_word w.prefix
  exact ⟨(to_stack r).tape,fun _ => reply_length _,(feed p).tape h⟩

theorem graph_table : Table id (fun n => (a n).bits) := by
  have v : (feed NatPolynomial.var).ctx.Small id := argument (feed NatPolynomial.var).ctx false
  exact to_table .var (from_queries v (reads .var) (fun _ _ => enough le_rfl))

def Reduction (f : ℕ → Word) := ∃ q, NatPolynomial q ∧ Table q f

theorem counting_table {f : ℕ → ℕ} (h : UnaryCounting f) :
    Reduction (fun n => (f n).bits) := by
  obtain ⟨A,Q,a₀,q₀,V,rfl⟩ := h
  let p := V.queries_poly
  exact ⟨_,p,to_table p (V.prefix_reduce (feed p).preserves (as_graph p))⟩

theorem complete :
    UnaryMP language ∧ ∀ L, UnaryMP L →
      ∃ b : ℕ → Bool, (∀ n, b n = true ↔ L n) ∧ Reduction (fun n => [b n]) := by
  refine ⟨⟨pairsCount,index,pairs_complete.1,selector_tape,fun _ => Iff.rfl⟩,?_⟩
  rintro L ⟨f,j,⟨A,Q,a₀,q₀,V,rfl⟩,t,e⟩
  let p := V.queries_poly
  let u := feed p
  have g := V.prefix_reduce u.preserves (as_graph p)
  have i : u.ctx.Small j := Small.apply_word (n := id) (argument u.ctx false) t.stack
  have r : u.ctx.Large (fun n => bit (V.witnesses n) (j n)) :=
    (g.div (Large.shift i)).mod (Large.const _ 2)
  have eq (n : ℕ) : 0 < bit (V.witnesses n) (j n) ↔ L n := by
    rw [e,bit]
    omega
  refine ⟨fun n => decide (0 < bit (V.witnesses n) (j n)),
    fun n => decide_eq_true_iff.trans (eq n),_,p,to_table p ?_⟩
  convert r.branch (Params.const _ [true]) (Params.const _ [false]) using 1
  funext n
  split <;> rename_i h₀ <;> simp [h₀]

end GraphCounts.BitLayer.Triangle
