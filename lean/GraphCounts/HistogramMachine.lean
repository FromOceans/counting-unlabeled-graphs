import GraphCounts.JointMachine

/-! An individual unweighted joint histogram entry on a single tape.
The parameters and all cell coordinates may depend on the input. -/
namespace GraphCounts.While.Params
open Mark Mark.Joint Binary Decode Finset
variable {X : Type} {C : Params X} {n c t i : X → ℕ} {L : List (X → ℕ)}
variable {m f : X → ℕ → ℕ}

theorem Cells.dilate (u : C.Cells L m f) (w : C.Small t) (ht : ∀ z, 0 < t z) :
    C.Cells (L.map (fun e z => t z * e z)) (fun z => multAt (t z) (m z))
      (fun z => sumAt (t z) (f z)) := by
  constructor
  · intro e he z
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact Nat.mul_pos (ht z) (u.pos l hl z)
  · intro e he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact w.mul (u.len l hl)
  · intro e he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    simp only [multAt,Nat.mul_div_cancel_left _ (ht _)]
    exact u.mult l hl
  · intro e he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    simp only [sumAt,Nat.mul_div_cancel_left _ (ht _)]
    exact w.mul (u.total l hl)

theorem digit_with {o : X → ℕ → ℕ} (g : C.Reads o) (a₀ : C.Small n) (v : C.Small c)
    (w : C.Small t) (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (hc : ∀ z, c z ≤ n z) (ht : ∀ z, 0 < t z) :
    C.Large (fun z => directDigit (o z) (n z) (c z) (t z) (row L z) (m z) (f z) (i z)) := by
  have q := w.mul a₀
  have e := solve_with _ g rfl q v (fun z => (hc z).trans (Nat.le_mul_of_pos_left _ (ht z)))
    (u.dilate w ht)
  have num := e.mul (a₀.fact.mul (w.large.pow v))
  have den := q.fact.mul (Large.shift ((w.div (Small.const C 2)).mul
    (((Small.const C 2).mul v).sub s)))
  have r := Large.shift w
  simpa only [directDigit,measured_eq,row,dilate,List.map_map,Function.comp_def] using
    ((num.div den).div (r.pow b)).mod r

theorem digit_large (g : GraphTapePoly) (a₀ : C.Small n) (v : C.Small c)
    (w : C.Small t) (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (hc : ∀ z, c z ≤ n z) (ht : ∀ z, 0 < t z) :
    C.Large (fun z => directDigit a (n z) (c z) (t z) (row L z) (m z) (f z) (i z)) :=
  digit_with (graph_reads C g) a₀ v w b u s hc ht

noncomputable def cell (n c : ℕ) (L : List ℕ) (m f : ℕ → ℕ) (i : ℕ) :=
  ((univ : Finset (PermN n)).filter (fun p => cycles p = c ∧
    test L m f (shape p).parts ∧ E p = i)).card

theorem cell_large (g : GraphTapePoly) (a₀ : C.Small n) (v : C.Small c)
    (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (hc : ∀ z, c z ≤ n z) (hn : ∀ z, (row L z).Nodup)
    (h1 : ∀ z, 1 ∈ row L z) (h2 : ∀ z, 2 ∈ row L z) (hf : ∀ z, f z 1 = c z)
    (valid : ∀ z, ∀ e ∈ row L z, 0 < e ∧ m z e ≤ c z ∧ f z e ≤ e*c z) :
    C.Large (fun z => cell (n z) (c z) (row L z) (m z) (f z) (i z)) := by
  have w := ((Small.const C 2).mul (a₀.mul a₀)).succ
  have e := digit_large g a₀ v w b u s hc (fun _ => Nat.succ_pos _)
  have eq (z : X) : directDigit a (n z) (c z) (stretchFactor (n z))
      (row L z) (m z) (f z) (i z) = cell (n z) (c z) (row L z) (m z) (f z) (i z) := by
    rw [digit_eq]
    exact unweighted_correct _ _ (concrete_radix _).1 (concrete_radix _).2 (hc z)
      (hn z) (h1 z) (h2 z) (hf z) (valid z) _ (fun _ => rfl) (i z)
  simp only [← eq]
  exact e

end GraphCounts.While.Params
