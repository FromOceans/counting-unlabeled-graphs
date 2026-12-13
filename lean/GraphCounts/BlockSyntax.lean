import GraphCounts.RowSyntax

/-! Compile one fixed relation block. Its number of possible rows is
computed by a fixed power instead of a search through row assignments. -/
namespace GraphCounts.Filter
open Arithmetic Decode Decode.Row Expr
variable {k : ℕ}

def cellsPow (k d : ℕ) : E k :=
  prod (fun _ => slot (.param .cells)) (List.range d)

theorem cells_pow (v : Env k) (d : ℕ) :
    ((cellsPow k d).run v.read).val = v.m^d := by
  rw [cellsPow,prod_val,← List.prod_toFinset _ List.nodup_range,List.toFinset_range]
  simp [Expr.run,Scalar.lit,Env.read,Parameter.get,Env.m]

def cycleSum (C : Finset (Fin k)) : E k :=
  sum (fun i => slot (.cycles i)) (C.sort (· ≤ ·))

theorem cycle_sum (v : Env k) (C : Finset (Fin k)) :
    ((cycleSum C).run v.read).val = ∑ i ∈ C, v.u.cycles i := by
  rw [cycleSum,sum_val,← List.sum_toFinset _ (Finset.sort_nodup _ _)]
  simp [Expr.run,Env.read,Scalar.lit]

def radiusCode (i : Fin k) (d : ℕ) : E k :=
  bin .add (slot (.param .cells))
    (bin .mul (bin .add (slot (.cycles i)) (lit 1)) (lit (2^d+2*d+4)))

theorem radius_ok (v : Env k) (i : Fin k) (d : ℕ) :
    ((radiusCode i d).run v.read).val = radius v.m (v.u.cycles i) d := rfl

def pairCode (S : Finset ℕ) (i l : Fin k) : T k :=
  .both (.le (bin .mul (lit (2*(S.card+1)))
    (bin .add (bin .mul (slot (.cycles i)) (slot (.cycles l))) (lit 1))) (slot .denom))
    (.eq (bin .div (slot (.matrix i l)) (floorCode S))
      (if i = l then slot (.cycles i) else lit 0))

theorem pair_ok (v : Env k) (S : Finset ℕ) (i l : Fin k) :
    ((pairCode S i l).run v.read).ok = true ↔
      2*(S.card+1)*(v.u.cycles i*v.u.cycles l+1) ≤ denominator v.r ∧
      v.u.matrix i l / floorProduct (fun a => (searchBand v.r v.m a).1) S =
        if i = l then v.u.cycles i else 0 := by
  by_cases h : i = l <;> simp only [pairCode,h,if_true,if_false,Test.run,Check.both,
    Bool.and_eq_true,Check.eq,Check.le,Check.test,decide_eq_true_eq,Expr.run,Scalar.bin,
    Scalar.lit,Event.out,Op.eval,Env.read,floor_ok]

def blockCode (S : Finset ℕ) (C : Finset (Fin k)) (a b : ℕ → Fin k) : T k :=
  let l := C.sort (· ≤ ·)
  let x := Test.all (fun j => (prefixTestCode (a j) (.low j)).both
    (prefixTestCode (b j) (.high j))) (S.sort (· ≤ ·))
  let y := Test.all (fun i => (Test.le (radiusCode i S.card) (slot .radius)).both
    (rowCode S i a b)) l
  let z := Test.eq (cycleSum C) (cellsPow k S.card)
  x.both (y.both (z.both (Test.all (fun i => Test.all (pairCode S i) l) l)))

theorem block_ok (v : Env k) (S : Finset ℕ) (C : Finset (Fin k)) (a b : ℕ → Fin k) :
    ((blockCode S C a b).run v.read).ok = true ↔
    (∀ j ∈ S, prefixTest v.s v.u (a j) (searchBand v.r v.m j).1 = true ∧
      prefixTest v.s v.u (b j) (searchBand v.r v.m j).2 = true) ∧
    (∀ i ∈ C, radius v.m (v.u.cycles i) S.card ≤ v.r ∧ rowTest v.s v.u v.m v.r S i a b = true) ∧
    (∑ i ∈ C, v.u.cycles i = v.m^S.card) ∧
    ∀ i ∈ C, ∀ l ∈ C, 2*(S.card+1)*(v.u.cycles i*v.u.cycles l+1) ≤ denominator v.r ∧
      v.u.matrix i l / floorProduct (fun j => (searchBand v.r v.m j).1) S =
        if i = l then v.u.cycles i else 0 := by
  simp only [blockCode,Test.run,Check.both,Bool.and_eq_true,Test.all_ok,Finset.mem_sort,
    prefix_ok,Env.endpoint,Check.le,Check.test,decide_eq_true_eq,radius_ok,Expr.run,Env.read,
    Scalar.lit,row_ok,Check.eq,cycle_sum,cells_pow,pair_ok]

end GraphCounts.Filter
