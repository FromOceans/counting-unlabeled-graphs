import GraphCounts.TrackLayout

/-! Recover the number of accepting certificates of prescribed length
from a graph-count prefix independent of the oracle answers. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
open Finset Decode.Row Colored Tables Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q]
variable (c : Codec A) (n q : ℕ) (start : Q) (accept : Q → Prop) (r : Rule A Q)

abbrev IndexSet (A Q : Type) := Option (Option (Index A Q))
def arity : IndexSet A Q → Type
  | none => Test
  | some i => inputs i

instance (i : IndexSet A Q) : Fintype (arity i) := by
  cases i <;> unfold arity <;> infer_instance

def liftClause {I : Type} (p : Spec (paint start accept r) scope I) :
    Spec (colors start accept r) schema I where
  whole := .inl p.whole
  part i := .inl (p.part i)
  sub := p.sub
  allow := p.allow
  label := p.label
  bit := p.bit

def program : (i : IndexSet A Q) → Spec (colors start accept r) schema (arity i)
  | none => clause c start accept r
  | some i => liftClause start accept r (clauses start accept r i)

def liftSize (u : SizeSpec (paint start accept r)) : SizeSpec (colors start accept r) :=
  ⟨.inl u.name,u.value,u.count⟩

def liftBinary (b : BinarySpec (paint start accept r) scope) :
    BinarySpec (colors start accept r) schema :=
  ⟨.inl b.name,b.value,b.left,b.right,b.ne,b.schema⟩

def maskSpec (k : Bool) : SizeSpec (colors start accept r) :=
  ⟨.inr (some k),true,len n q k⟩

variable (d : ℕ)
noncomputable def counts :=
  univ.toList.map (maskSpec n q start accept r) ++
    (sizeList start accept r d).map (liftSize start accept r)

noncomputable def binaries :=
  (univ.toList.map (matching start accept r)).map (liftBinary start accept r)

set_option maxHeartbeats 1200000

theorem conditions_iff (g : Assignment start accept r d) :
    conditions (program c start accept r) univ.toList (counts n q start accept r d)
      (binaries start accept r) g ↔ validAssignment c n q start accept r g := by
  unfold validAssignment
  rw [← Source.conditions_iff]
  simp only [conditions,counts,binaries,List.forall_mem_append,List.forall_mem_map,
    mem_toList,mem_univ,forall_const]
  constructor
  · rintro ⟨a,⟨b,e⟩,u⟩
    exact ⟨⟨fun i => a (some i),e,u⟩,b,a none⟩
  · rintro ⟨⟨a,e,u⟩,b,t⟩
    exact ⟨fun | none => t | some i => a i,⟨b,e⟩,u⟩

noncomputable def machine := tables (colors start accept r) schema bounded

noncomputable def pass := fun x u =>
  ((machine start accept r).scheme (d+1)).check x u &&
    checks bounded (program c start accept r) univ.toList (counts n q start accept r d)
      (binaries start accept r) (d+1) x u

noncomputable def menu := fun b : Decode.Row.Accepted (pass c n q start accept r d)
    (groupBudget (d+1) 6) => Decode.Row.sizes b.val

noncomputable def budget (m : ℕ) :=
  queryBudget m 6 (Fintype.card (Sigma (colors start accept r)))

theorem budget_poly : NatPolynomial (budget start accept r) := queryBudget_poly _ _

theorem query_subset : menuQueries (menu c n q start accept r d) ⊆
    range (budget start accept r (d+1)) :=
  menu_subset _ (fun b => Decode.Row.Layout.box_size b.val)

noncomputable def total (v : ↥(menuQueries (menu c n q start accept r d)) → ℕ) :=
  ((machine start accept r).layout (d+1)).countMenu (menu c n q start accept r d)
    (fun b => target b.val) v

theorem count_certificates (hn : n ≤ d+1) (hq : q ≤ d+1)
    (v : ↥(menuQueries (menu c n q start accept r d)) → ℕ)
    (hv : ∀ i, v i = GraphCounts.a i.val) :
    total c n q start accept r d v =
      (d+1).factorial ^ 6 * Nat.card (Winners c n q start accept r d) := by
  refine (count_checked bounded (program c start accept r) univ.toList
    (counts n q start accept r d) (binaries start accept r) v hv).trans ?_
  exact (Nat.card_congr (Equiv.subtypeEquivRight (conditions_iff c n q start accept r d))).trans
    (assignment_card c n q start accept r hn hq)

noncomputable def recover (v : Fin (budget start accept r (d+1)) → ℕ) :=
  total c n q start accept r d (fun i =>
    v ⟨i.val,mem_range.mp (query_subset c n q start accept r d i.property)⟩) /
    (d+1).factorial ^ 6

theorem recover_certificates (hn : n ≤ d+1) (hq : q ≤ d+1)
    (v : Fin (budget start accept r (d+1)) → ℕ) (hv : ∀ i, v i = GraphCounts.a i.val) :
    recover c n q start accept r d v = Nat.card (Winners c n q start accept r d) := by
  unfold recover
  rw [count_certificates c n q start accept r d hn hq _ (fun i => hv _),
    Nat.mul_div_cancel_left _ (pow_pos (Nat.factorial_pos _) _)]

variable (time : ℕ → ℕ)
noncomputable def prefixLength (x : ℕ) := budget start accept r (time x + 1)

noncomputable def bitLength (x : ℕ) :=
  prefixLength start accept r time x * (prefixLength start accept r time x ^ 2 + 1)

theorem prefix_poly (ht : NatPolynomial time) :
    NatPolynomial (prefixLength start accept r time) :=
  (budget_poly start accept r).comp (ht.add (.const 1))

theorem bits_poly (ht : NatPolynomial time) :
    NatPolynomial (bitLength start accept r time) :=
  (prefix_poly start accept r time ht).mul
    ((prefix_poly start accept r time ht).square.add (.const 1))

theorem bits_le (x : ℕ) :
    (∑ i ∈ range (prefixLength start accept r time x), (GraphCounts.a i).size) ≤
      bitLength start accept r time x := Source.prefix_bits _



noncomputable def terms (x : ℕ) :=
  boxBound (Fintype.card (Sigma (colors start accept r)) + (6+6))
    (groupBudget (time x + 1) 6)

theorem terms_poly (ht : NatPolynomial time) :
    NatPolynomial (terms start accept r time) :=
  (box_poly _).comp ((Tables.budget_poly 6).comp (ht.add (.const 1)))

theorem terms_le :
    Fintype.card (Decode.Row.Accepted (pass c n q start accept r (time n))
      (groupBudget (time n+1) 6)) ≤ terms start accept r time n :=
  accepted_card _ _

theorem raw_terms_le (x : ℕ) :
    Fintype.card (RawBox (Fintype.card (Sigma (colors start accept r)) + (6+6))
      (groupBudget (time x+1) 6)) ≤ terms start accept r time x := by
  simp [RawBox,terms,boxBound]

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate