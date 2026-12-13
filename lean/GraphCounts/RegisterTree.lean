import GraphCounts.PairPass

/-! A typed syntax for register program construction. A node denotes one
combinator. The interpreter records visits to code during construction. -/
namespace GraphCounts.Register
open Arithmetic

inductive Tree : Type → Type → Type 1
  | ret {ι κ} (w : κ → Src ι) : Tree ι κ
  | rename {ι κ σ} (w : ι → Src σ) (p : Tree ι κ) : Tree σ κ
  | keep {ι κ} (p : Tree ι κ) : Tree ι (ι ⊕ κ)
  | seq {ι κ σ} (p : Tree ι κ) (q : Tree κ σ) : Tree ι σ
  | pair {ι κ σ} (p : Tree ι κ) (q : Tree ι σ) : Tree ι (κ ⊕ σ)
  | bin {ι} (o : Op) (p q : Tree ι Unit) : Tree ι Unit

namespace Tree
open Pass Code
variable {ι κ σ : Type}

def nodes {ι κ : Type} : Tree ι κ → ℕ
  | .ret _ => 1
  | .rename _ p | .keep p => p.nodes+1
  | .seq p q | .pair p q | .bin _ p q => p.nodes+q.nodes+1

def code {ι κ : Type} : Tree ι κ → Code ι κ
  | .ret w => .ret w
  | .rename w p => p.code.rewire w
  | .keep p => p.code.keep
  | .seq p q => p.code.seq q.code
  | .pair p q => p.code.pair q.code
  | .bin o p q => Code.binary o p.code q.code

def run {ι κ : Type} : Tree ι κ → Code ι κ × ℕ
  | .ret w => (.ret w,1)
  | .rename w p =>
    let a := p.run
    let b := route w a.1
    (b.1,a.2+b.2+1)
  | .keep p =>
    let a := p.run
    let b := carry id a.1
    (b.1,a.2+b.2+1)
  | .seq p q =>
    let a := p.run
    let b := q.run
    let c := chain a.1 b.1
    (c.1,a.2+b.2+c.2+1)
  | .pair p q =>
    let a := p.run
    let b := q.run
    let c := combine a.1 b.1
    (c.1,a.2+b.2+c.2+1)
  | .bin o p q =>
    let a := p.run
    let b := q.run
    let c := operation o a.1 b.1
    (c.1,a.2+b.2+c.2+1)

theorem run_code (p : Tree ι κ) : p.run.1 = p.code := by
  induction p <;> simp_all only [run,code,route_eq,fast_keep,chain_eq,combine_eq,operation_eq]

theorem visits (p : Tree ι κ) : p.run.2 ≤ p.nodes*(5*p.code.gates+11) := by
  induction p with
  | ret => simp [run,nodes,code,gates]
  | rename w p ih | keep p ih =>
    simp only [run,run_code,nodes,code,route_eq,fast_keep,rewire_gates,keep_gates]
    nlinarith
  | seq p q a b | pair p q a b | bin _ p q a b =>
    simp only [run,run_code,nodes,code,chain_eq,combine_eq,operation_eq,
      seq_gates,pair_gates,binary_gates]
    nlinarith [Nat.zero_le (p.nodes*q.code.gates),Nat.zero_le (q.nodes*p.code.gates)]

end Tree
end GraphCounts.Register
