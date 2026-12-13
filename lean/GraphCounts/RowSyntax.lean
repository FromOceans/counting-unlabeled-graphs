import GraphCounts.TestSyntax

/-! Fixed syntax for prime prefixes and interval membership. The input
environment contains the target and the precomputed row parameters. -/
namespace GraphCounts.Filter
open Arithmetic Decode Decode.Row

inductive Cut (k : ℕ)
  | low (j : ℕ)
  | high (j : ℕ)
  | aux (i : Fin k)

inductive Key (k : ℕ)
  | size (i : Fin k)
  | cycles (i : Fin k)
  | fixed (i : Fin k)
  | matrix (i j : Fin k)
  | point (a : Cut k)
  | count (a : Cut k)
  | mass (a : Cut k)
  | param (a : Parameter)
  | radius
  | denom

structure Env (k : ℕ) where
  n : ℕ
  q : ℕ
  d : ℕ
  r : ℕ
  cut : Fin k → ℕ
  s : Fin k → ℕ
  u : Target k

variable {k : ℕ}
def Env.m (v : Env k) := v.d+1

def Env.endpoint (v : Env k) : Cut k → ℕ
  | .low j => (searchBand v.r v.m j).1
  | .high j => (searchBand v.r v.m j).2
  | .aux i => v.cut i

def Env.read (v : Env k) : Key k → ℕ
  | .size i => v.s i
  | .cycles i => v.u.cycles i
  | .fixed i => v.u.fixed i
  | .matrix i j => v.u.matrix i j
  | .point a => v.endpoint a
  | .count a => (initialPrimes (v.endpoint a)).card
  | .mass a => ∑ x ∈ initialPrimes (v.endpoint a), x
  | .param a => a.get v.n v.q v.d
  | .radius => v.r
  | .denom => denominator v.r

abbrev E (k : ℕ) := Expr (Key k)
abbrev T (k : ℕ) := Test (Key k)
open Expr

def diagonal (i : Fin k) : T k :=
  .eq (slot (.matrix i i)) (bin .add (slot (.size i)) (bin .mul (slot (.cycles i))
    (bin .sub (slot (.cycles i)) (lit 1))))

def prefixTestCode (i : Fin k) (a : Cut k) : T k :=
  .both (.eq (slot (.fixed i)) (lit 0))
    (.both (.eq (slot (.cycles i)) (slot (.count a)))
      (.both (.eq (slot (.size i)) (slot (.mass a))) (diagonal i)))

theorem prefix_ok (v : Env k) (i : Fin k) (a : Cut k) :
    ((prefixTestCode i a).run v.read).ok = true ↔
      prefixTest v.s v.u i (v.endpoint a) = true := by
  simp only [prefixTestCode,diagonal,Test.run,Check.both,Check.eq,Check.test,Expr.run,
    Env.read,Scalar.bin,Scalar.lit,Event.out,Op.eval,prefixTest,Bool.and_eq_true,decide_eq_true_eq]

def scoreCode (i a b : Fin k) : E k :=
  bin .sub (bin .sub (slot (.matrix b i)) (slot (.matrix a i)))
    (bin .mul (slot (.param .cells)) (slot (.cycles i)))

theorem score_ok (v : Env k) (i a b : Fin k) :
    ((scoreCode i a b).run v.read).val = matrixScore v.u v.m i a b := rfl

def floorCode (S : Finset ℕ) : E k :=
  prod (fun a => slot (.point (.low a))) (S.sort (· ≤ ·))

theorem floor_ok (v : Env k) (S : Finset ℕ) :
    ((floorCode S).run v.read).val = floorProduct (fun a => (searchBand v.r v.m a).1) S := by
  rw [floorCode,prod_val,← List.prod_toFinset _ (Finset.sort_nodup _ _)]
  simp [floorProduct,Expr.run,Env.read,Env.endpoint,Scalar.lit]

def rowCode (S : Finset ℕ) (i : Fin k) (a b : ℕ → Fin k) : T k :=
  let c := slot (.cycles i)
  .both (.lt (slot (.size i)) (bin .mul (bin .add c (lit 1)) (floorCode S)))
    (Test.all (fun j =>
      let z := scoreCode i (a j) (b j)
      .both (.le (bin .mul c (bin .sub (slot (.point (.low j))) (lit 1))) z)
        (.le z (bin .mul c (bin .sub (slot (.point (.high j))) (lit 1)))))
      (S.sort (· ≤ ·)))

theorem row_ok (v : Env k) (S : Finset ℕ) (i : Fin k) (a b : ℕ → Fin k) :
    ((rowCode S i a b).run v.read).ok = true ↔
      rowTest v.s v.u v.m v.r S i a b = true := by
  simp only [rowCode,Test.run,Check.both,Bool.and_eq_true,Test.all_ok,Finset.mem_sort,
    Check.lt,Check.le,Check.test,decide_eq_true_eq,Expr.run,Scalar.bin,Scalar.lit,Event.out,
    Op.eval,Env.read,Env.endpoint,score_ok,floor_ok,rowTest]

end GraphCounts.Filter
