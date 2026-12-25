import GraphCounts.BandMachine

/-! A single machine computes the verifier correction factor. Row products
are evaluated coordinatewise, without listing assignments to a schema. -/
namespace GraphCounts.While.Params
open Finset Decode Decode.Row Decode.Row.Tables
variable {X I : Type} {C : Params X} {a b m : X → ℕ} {c t K : ℕ}

theorem large_prod (s : Finset I) (f : X → I → ℕ)
    (h : ∀ i, C.Large (fun z => f z i)) :
    C.Large (fun z => ∏ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Large.const C 1
  | @insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

theorem interval_large (u : C.Small a) (v : C.Small b) :
    C.Large (fun z => ∏ x ∈ primeBand (a z) (b z), x) := by
  have e (l r : ℕ) : primeBand l r =
      (range r).filter (fun i => l ≤ i ∧ i.Prime) := by
    ext i
    simp only [mem_band,mem_filter,mem_range]
    tauto
  simp only [e,prod_filter]
  have i := index_small v
  exact product v (fun z j => if a z ≤ j ∧ j.Prime then j else 1)
    ((((u.weaken v).le i).and i.prime).choose i.large (Large.const _ 1))

theorem Small.common (h : C.Small m) (K : ℕ) :
    C.Small (fun z => commonRadius (m z) K) := h.poly (common_poly K)

theorem cutoff_small (h : C.Small m) (i : Fin (c+(K+K))) :
    C.Small (fun z => cutoff (m z) c K i) := by
  cases i using Fin.addCases with
  | left i => simpa only [cutoff,Fin.addCases_left] using Small.const C 0
  | right i =>
    cases i using Fin.addCases with
    | left j =>
      simpa only [cutoff,Fin.addCases_left,Fin.addCases_right] using
        (band_machine j.val (h.common K) h).1
    | right j =>
      simpa only [cutoff,Fin.addCases_right] using (band_machine j.val (h.common K) h).2

theorem rows_large (h : C.Small m) [∀ z, NeZero (m z)] (K : ℕ) (S : Finset ℕ) :
    C.Large (fun z => ∏ x ∈ rowCodes (m z) K S, x) := by
  simp only [row_product]
  have e := large_prod S (fun z j => ∏ x ∈ found (commonRadius (m z) K) (m z) j, x)
    (C := C) (fun j => interval_large (band_machine j (h.common K) h).1
      (band_machine j (h.common K) h).2)
  exact e.pow (h.poly (Mark.Joint.NatPolynomial.var.pow (S.card-1)))

theorem correction_large (T : Tables c t K) (h : C.Small m) [∀ z, NeZero (m z)] :
    C.Large (fun z => ∏ j, (T.layout (m z)).correction j) := by
  simp only [Layout.correction_eq,Fintype.prod_option,Layout.weight]
  refine Large.mul ?_ ?_
  · refine large_prod ((T.layout 1).groups none)
      (fun z i => Decode.z (lists (T.layout (m z)).aux i)) ?_
    intro i
    simp only [← Arithmetic.aux_product_val T,Arithmetic.auxProduct,Arithmetic.primeProduct_val]
    exact interval_large (Small.const C 0) (cutoff_small h i)
  · exact large_prod univ (fun z j => ∏ x ∈ rowCodes (m z) K (T.schema j), x)
      (fun j => rows_large h K (T.schema j))

end GraphCounts.While.Params
