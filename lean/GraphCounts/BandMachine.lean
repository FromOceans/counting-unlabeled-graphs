import GraphCounts.BandArithmetic

/-! Preserve the lexicographic order of the original search. We find
the first row containing any success, then the first success in that row. -/
namespace GraphCounts.While.Params
open Decode Decode.Row

def rowHit (N : ℕ) (p : ℕ × ℕ → Bool) (i : ℕ) :=
  ((List.range N).find? (fun j => p (i,j))).isSome

def firstRow (N : ℕ) (p : ℕ × ℕ → Bool) :=
  first N (fun i => rowHit N p i = true)

theorem find_product (L : List ℕ) (N : ℕ) (p : ℕ × ℕ → Bool) :
    (L ×ˢ List.range N).find? p =
      (L.find? (rowHit N p)).bind (fun i =>
        ((List.range N).find? (fun j => p (i,j))).map (fun j => (i,j))) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.find?_append,List.find?_map,ih,List.find?_cons]
    cases e : (List.range N).find? (fun j => p (i,j)) <;>
      simp [rowHit,Function.comp_def,e]

theorem first_bool (N : ℕ) (p : ℕ → Bool) :
    first N (fun i => p i = true) = ((List.range N).find? p).getD 0 := by
  simp [first,List.headD_eq_head?_getD]

theorem pair_search (N : ℕ) (p : ℕ × ℕ → Bool) :
    ((List.range N ×ˢ List.range N).find? p).getD (0,0) =
      (firstRow N p,first N (fun j => p (firstRow N p,j) = true)) := by
  rw [find_product,firstRow,first_bool,first_bool]
  cases e : (List.range N).find? (rowHit N p) with
  | some i =>
    cases h : (List.range N).find? (fun j => p (i,j)) with
    | none =>
      have t := List.find?_some e
      simp [rowHit,h] at t
    | some j => simp [h]
  | none =>
    cases N with
    | zero => simp
    | succ n =>
      have h := List.find?_eq_none.mp e 0 (by simp)
      have q : (List.range (n+1)).find? (fun j => p (0,j)) = none := by
        by_contra ne
        exact h (Option.isSome_iff_ne_none.mpr ne)
      simp [q]

variable {X : Type} {C : Params X} {r m i : X → ℕ}

def width (r l : ℕ) := 2*scale r l+1

theorem width_small (l : ℕ) (a : C.Small r) :
    C.Small (fun z => width (r z) l) :=
  ((Small.const C 2).mul (a.bandScale l)).succ

theorem row_check (l : ℕ) (a : C.Small r) (b : C.Small m) (x : C.Small i) :
    C.Checks (fun z => rowHit (width (r z) l) (passes (r z) (m z) l) (i z) = true) := by
  have w := width_small l a
  have t := pass_check l (a.weaken w) (b.weaken w) (x.weaken w) (index_small w)
  apply (all_below w (fun z j => ¬passes (r z) (m z) l (i z,j) = true) t.not).not.congr
  intro z
  simp [rowHit,List.find?_isSome]

theorem band_machine (l : ℕ) (a : C.Small r) (b : C.Small m) :
    C.Small (fun z => (searchBand (r z) (m z) l).1) ∧
    C.Small (fun z => (searchBand (r z) (m z) l).2) := by
  have w := width_small l a
  have x := index_small w
  have y := index_small x
  have t : C.Small (fun z => firstRow (width (r z) l) (passes (r z) (m z) l)) :=
    first_small w (fun z k => rowHit (width (r z) l) (passes (r z) (m z) l) k = true)
      (row_check l (a.weaken w) (b.weaken w) x)
      (row_check l ((a.weaken w).weaken x) ((b.weaken w).weaken x) y)
  simp only [searchBand,Row.candidates,pair_search]
  exact ⟨t,first_small w (fun z j => passes (r z) (m z) l
    (firstRow (width (r z) l) (passes (r z) (m z) l),j) = true)
    (pass_check l (a.weaken w) (b.weaken w) (t.weaken w) x)
    (pass_check l ((a.weaken w).weaken x) ((b.weaken w).weaken x)
      ((t.weaken w).weaken x) y)⟩

end GraphCounts.While.Params
