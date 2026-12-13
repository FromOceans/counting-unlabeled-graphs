import GraphCounts.BlockSyntax

/-! Compile an entire static plan to one finite test independent of n.
In particular, no row code set is constructed by this predicate. -/
namespace GraphCounts.Filter
open Arithmetic Decode Decode.Row Expr
variable {c t K : ℕ}

def environment (K : ℕ) (n q d : ℕ) (s : Fin (c+(K+K)) → ℕ)
    (u : Target (c+(K+K))) : Env (c+(K+K)) :=
  ⟨n,q,d,commonRadius (d+1) K,Tables.cutoff (d+1) c K,s,u⟩

variable [NeZero K] (P : StaticPlan c t K)
def block (j : Fin t) : T (c+(K+K)) :=
  let a := P.T.scheme 1
  blockCode (P.T.schema j) ((P.T.layout 1).groups (some j)) a.left a.right

def layoutTest : T (c+(K+K)) :=
  .both (Test.all (fun i => prefixTestCode i (.aux i))
    (((P.T.layout 1).groups none).sort (· ≤ ·))) (Test.all (block P) (indices t))

def compile : T (c+(K+K)) :=
  let a := Test.all (fun z => Test.eq
    (bin .div (slot (.matrix z.1 z.2.1)) (floorCode z.2.2)) (lit 0)) P.pairs
  let b := Test.all (fun z => Test.eq (slot (.cycles z.1)) (slot (.param z.2))) P.counts
  let e := Test.all (fun i => (Test.eq (slot (.cycles i)) (slot (.param .cells))).both
    (diagonal i)) P.binary
  (layoutTest P).both ((a.both b).both e)

variable (n q d : ℕ) (s : Fin (c+(K+K)) → ℕ) (u : Target (c+(K+K)))

theorem block_eq (j : Fin t) :
    ((block P j).run (environment K n q d s u).read).ok = true ↔
      (P.T.scheme (d+1)).checkBlock s u j = true := by
  rw [block,Scheme.checkBlock]
  simp only [block_ok,decide_eq_true_eq,Tables.scheme,Tables.layout,rowCodes_card,
    environment,Env.m,Layout.groups]

theorem layout_eq :
    ((layoutTest P).run (environment K n q d s u).read).ok = true ↔
      (P.T.scheme (d+1)).check s u = true := by
  simp only [layoutTest,Test.run,Check.both,Bool.and_eq_true,Test.all_ok,Finset.mem_sort,
    block_eq,prefix_ok,Scheme.check,decide_eq_true_eq,indices,List.mem_finRange,true_implies]
  rfl

theorem compile_eq :
    ((compile P).run (environment K n q d s u).read).ok = P.test n q d s u := by
  apply Bool.eq_iff_iff.mpr
  simp only [compile,Test.run,Check.both,Bool.and_eq_true,layout_eq,Test.all_ok,Check.eq,
    Check.test,decide_eq_true_eq,Expr.run,Scalar.bin,Scalar.lit,Event.out,Op.eval,floor_ok,
    diagonal,StaticPlan.test,List.all_eq_true]
  rfl

end GraphCounts.Filter
