import GraphCounts.SourceLayout

/-! A nonadaptive oracle identity for the number of accepted initial tapes.
The graph prefix depends on the finite machine and domain size only. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
open Finset Decode.Row Colored Tables Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q]
variable (start : Q) (accept : Q → Prop) (r : Rule A Q)

def inputs : Option (Index A Q) → Type
  | none => Bit A Q
  | some i => args i

instance (i : Option (Index A Q)) : Fintype (inputs i) := by
  cases i <;> unfold inputs <;> infer_instance

def includeSpec {I : Type} (p : Spec (colors start accept r) fields I) :
    Spec (paint start accept r) scope I where
  whole := .inl p.whole
  part i := .inl (p.part i)
  sub := p.sub
  allow := p.allow
  label := p.label
  bit := p.bit

def clauses : (i : Option (Index A Q)) → Spec (paint start accept r) scope (inputs i)
  | none => checkSource start accept r
  | some i => includeSpec start accept r (program start accept r i)

def matching (p : Pair) : BinarySpec (paint start accept r) scope :=
  ⟨.inl (.inl (.link p.val.1 p.val.2)),true,p.val.1.val,p.val.2.val,
    fun e => p.property (Fin.ext e),rfl⟩

noncomputable def sizeList (d : ℕ) : List (SizeSpec (paint start accept r)) :=
  ⟨.inl (.inl (.src .firstTime)),true,1⟩ ::
  ⟨.inl (.inl (.src .lastTime)),true,1⟩ ::
  ⟨.inl (.inl (.src .nextTime)),true,d⟩ ::
  univ.toList.map fun i : Fin 6 => ⟨.inl (.inl (.link i i)),true,d+1⟩

set_option maxHeartbeats 1000000
variable (d : ℕ)
theorem conditions_iff (f : Full start accept r d) :
    conditions (clauses start accept r) univ.toList (sizeList start accept r d)
      (univ.toList.map (matching start accept r)) f ↔ feasible start accept r f := by
  simp only [conditions,sizeList,List.forall_mem_cons,List.forall_mem_map,mem_toList,
    mem_univ,forall_const]
  constructor
  · rintro ⟨hc,⟨hf,hl,hn,hd⟩,hp⟩
    exact ⟨⟨fun i => hc (some i),hd,hp⟩,⟨hf,hl,hn⟩,hc none⟩
  · rintro ⟨⟨hc,hd,hp⟩,⟨hf,hl,hn⟩,ht⟩
    exact ⟨fun | none => ht | some i => hc i,⟨hf,hl,hn,hd⟩,hp⟩

noncomputable def machine := tables (paint start accept r) scope bound

noncomputable def pass := fun n u =>
  ((machine start accept r).scheme (d+1)).check n u &&
    checks bound (clauses start accept r) univ.toList (sizeList start accept r d)
      (univ.toList.map (matching start accept r)) (d+1) n u

noncomputable def menu := fun b : Decode.Row.Accepted (pass start accept r d)
    (groupBudget (d+1) 6) => Decode.Row.sizes b.val

noncomputable def budget (m : ℕ) :=
  queryBudget m 6 (Fintype.card (Sigma (paint start accept r)))

theorem budget_poly : NatPolynomial (budget start accept r) := queryBudget_poly _ _

theorem query_subset : menuQueries (menu start accept r d) ⊆
    range (budget start accept r (d+1)) :=
  menu_subset _ (fun b => Decode.Row.Layout.box_size b.val)

noncomputable def total (v : ↥(menuQueries (menu start accept r d)) → ℕ) :=
  ((machine start accept r).layout (d+1)).countMenu (menu start accept r d)
    (fun b => target b.val) v

theorem count_tapes (v : ↥(menuQueries (menu start accept r d)) → ℕ)
    (hv : ∀ q, v q = GraphCounts.a q.val) :
    total start accept r d v = (d+1).factorial ^ 6 * Nat.card (Joint.Accepted start accept r d) := by
  refine (count_checked bound (clauses start accept r) univ.toList
    (sizeList start accept r d) (univ.toList.map (matching start accept r)) v hv).trans ?_
  exact (Nat.card_congr (Equiv.subtypeEquivRight (conditions_iff start accept r d))).trans
    (feasible_card start accept r d)


noncomputable def recoverTapes (v : Fin (budget start accept r (d+1)) → ℕ) :=
  total start accept r d (fun q =>
    v ⟨q.val,mem_range.mp (query_subset start accept r d q.property)⟩) / (d+1).factorial ^ 6

theorem recover_tapes (v : Fin (budget start accept r (d+1)) → ℕ)
    (hv : ∀ q, v q = GraphCounts.a q.val) :
    recoverTapes start accept r d v = Nat.card (Joint.Accepted start accept r d) := by
  unfold recoverTapes
  rw [count_tapes start accept r d _ (fun q => hv _),
    Nat.mul_div_cancel_left _ (pow_pos (Nat.factorial_pos _) _)]

noncomputable def bitBudget (m : ℕ) :=
  budget start accept r m * (budget start accept r m ^ 2 + 1)

theorem bitBudget_poly : NatPolynomial (bitBudget start accept r) :=
  (budget_poly start accept r).mul ((budget_poly start accept r).square.add (.const 1))

theorem prefix_bits (k : ℕ) :
    ∑ i ∈ range k, (GraphCounts.a i).size ≤ k * (k ^ 2 + 1) := by
  have h (i : ℕ) (hi : i ∈ range k) : (GraphCounts.a i).size ≤ k ^ 2 + 1 := by
    apply Nat.size_le.mpr
    apply lt_of_le_of_lt (count_upper i)
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    rw [sq]
    exact Nat.lt_succ_of_le (Mark.choose_bits (mem_range.mp hi).le)
  apply (sum_le_sum h).trans
  rw [sum_const,smul_eq_mul,card_range]

/-- Resource summary only. The concrete decoder is given by recoverTapes.
This existential statement by itself imposes no time bound on decoding. -/
theorem oracle_prefix :
    ∃ p b : ℕ → ℕ, NatPolynomial p ∧ NatPolynomial b ∧
      ∀ t : ℕ, (∑ i ∈ range (p (t+1)), (GraphCounts.a i).size) ≤ b (t+1) ∧
      ∃ decode : (Fin (p (t+1)) → ℕ) → ℕ, ∀ v, (∀ i, v i = GraphCounts.a i.val) →
        decode v = Nat.card (Joint.Accepted start accept r t) :=
  ⟨budget start accept r,bitBudget start accept r,budget_poly start accept r,
    bitBudget_poly start accept r,fun t => ⟨prefix_bits _,recoverTapes start accept r t,
      recover_tapes start accept r t⟩⟩

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
