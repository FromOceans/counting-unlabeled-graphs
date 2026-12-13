import GraphCounts.OracleComposition

/-! Eliminate the dependence of clause compilation on the domain size.
The run-time data are the three varying counts and a fixed finite program. -/
namespace GraphCounts.Decode.Row
open Finset Tables Colored
variable {c t K m : ℕ}

inductive Parameter | unary | certificate | transitions | cells | one
  deriving DecidableEq

def Parameter.get (n q d : ℕ) : Parameter → ℕ
  | .unary => n
  | .certificate => q
  | .transitions => d
  | .cells => d+1
  | .one => 1

structure StaticPlan (c t K : ℕ) where
  T : Tables c t K
  pairs : List (Fin (c+(K+K)) × Fin (c+(K+K)) × Finset ℕ)
  counts : List (Fin (c+(K+K)) × Parameter)
  binary : List (Fin (c+(K+K)))

namespace StaticPlan
variable (P : StaticPlan c t K)

def test [NeZero K] (n q d : ℕ) (s : Fin (c+(K+K)) → ℕ) (u : Target (c+(K+K))) :=
  let m := d+1
  (P.T.scheme m).check s u &&
    (P.pairs.all (fun p => decide (u.matrix p.1 p.2.1 /
      floorProduct (fun j => (searchBand (commonRadius m K) m j).1) p.2.2 = 0)) &&
     P.counts.all (fun z => decide (u.cycles z.1 = z.2.get n q d)) &&
     P.binary.all (fun i => decide (u.cycles i = m ∧
       u.matrix i i = s i + u.cycles i*(u.cycles i-1))))

def factor (d : ℕ) := ∏ j, (P.T.layout (d+1)).correction j

def run [NeZero K] (n q d : ℕ) (oracle : ℕ → ℕ) :=
  let Z := P.factor d
  (∑ x, scanEntry (groupBudget (d+1) K) (P.test n q d)
    (fun s u => directFamilies oracle s u Z) x) / (d+1).factorial^6

end StaticPlan

def erasePair {T : Tables c t K} [NeZero m] (p : T.ForbiddenPair (m := m)) :=
  (p.a,p.b,T.schema p.left ∩ T.schema p.right)

theorem erased_pairs {J : Type} [Fintype J] {C : J → Type} [∀ j, Fintype (C j)]
    {S : J → Finset ℕ} (bound : ∀ j, S j ⊆ range K)
    {I : Type} [Fintype I] (p : Spec C S I) [NeZero m] :
    ((p.compile bound (m := m)).pairs.map erasePair) =
      ((p.compile bound (m := 1)).pairs.map erasePair) := by
  simp only [Clause.pairs,List.map_map]
  rfl

end GraphCounts.Decode.Row

namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
open Finset Decode.Row Colored
variable {A Q : Type} [Fintype A] [Fintype Q]
variable (c : Codec A) (start : Q) (accept : Q → Prop) (r : Rule A Q)

noncomputable def fixedPlan :=
  let T := machine start accept r
  let idOf := fun s : SizeSpec (colors start accept r) => group (K := 6)
    (colors start accept r) s.name s.value
  let clauses := univ.toList.flatMap fun j =>
    (((program c start accept r j).compile bounded (m := 1)).pairs.map erasePair)
  let masks := univ.toList.map fun k : Bool =>
    (idOf (maskSpec 0 0 start accept r k),if k then Parameter.certificate else Parameter.unary)
  let tail := (Source.sizeList start accept r 0).map (liftSize start accept r)
  let desc := tail.zip ([Parameter.one,.one,.transitions] ++ List.replicate 6 .cells)
  let counts' := masks ++ desc.map fun z => (idOf z.1,z.2)
  let bs := (binaries start accept r).map fun b => (b.compile bounded (m := 1)).group
  (⟨T,clauses,counts',bs⟩ : StaticPlan _ _ _)

set_option maxHeartbeats 1600000

theorem fixed_counts (n q d : ℕ) :
    (fixedPlan c start accept r).counts.map (fun z => (z.1,z.2.get n q d)) =
      (counts n q start accept r d).map (fun s =>
        (group (K := 6) (colors start accept r) s.name s.value,s.count)) := by
  simp only [fixedPlan,counts,Source.sizeList,List.map_append,List.map_map,List.map_cons,
    List.zip_cons_cons,List.cons_append,List.nil_append]
  congr 1
  · apply List.map_congr_left
    intro k _
    cases k <;> rfl
  · simp only [liftSize,Parameter.get]
    congr 1
    congr 1
    congr 1
    have h : (univ : Finset (Fin 6)).toList.length = 6 := by simp
    generalize (univ : Finset (Fin 6)).toList = l at h ⊢
    conv_lhs => arg 2; arg 2; rw [← h]
    clear h
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.length_cons,List.replicate_succ,List.map_cons,List.zip_cons_cons]
      exact congrArg (List.cons _) ih

theorem fixed_test (n q d : ℕ) :
    (fixedPlan c start accept r).test n q d = pass c n q start accept r d := by
  funext s u
  have countsEq := congrArg (fun l : List (Fin (Fintype.card (Sigma (colors start accept r)) + (6+6)) × ℕ) => l.all (fun z => decide (u.cycles z.1 = z.2)))
    (fixed_counts c start accept r n q d)
  simp only [List.all_map,Function.comp_def] at countsEq
  unfold StaticPlan.test pass checks
  rw [countsEq]
  have eq (j : IndexSet A Q) := erased_pairs (m := d+1) bounded (program c start accept r j)
  simp only [fixedPlan,← eq]
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  rfl

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate

namespace GraphCounts.UnaryVerifier
open Decode.Row Mark.Joint
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def programData := fixedPlan V.codec V.start V.accept V.rule

theorem program_eq (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    V.programData.run n (V.length n) (V.steps n) (lookup v) = V.scan n v := by
  unfold programData StaticPlan.run
  rw [fixed_test]
  rfl

theorem program_correct (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    V.programData.run n (V.length n) (V.steps n) (lookup v) = V.witnesses n :=
  (V.program_eq n v).trans (V.scan_correct n v hv)

theorem fixed_program :
    ∃ (c t : ℕ) (P : StaticPlan c t 6),
      ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
        P.run n (V.length n) (V.steps n) (lookup v) = V.witnesses n :=
  ⟨_,_,V.programData,V.program_correct⟩

end GraphCounts.UnaryVerifier
