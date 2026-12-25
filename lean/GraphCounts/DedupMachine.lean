import GraphCounts.HistogramMachine
import GraphCounts.FamilyPredicate

/-! Equality of two mark lengths can depend on the input. For a fixed
list of candidate marks, test for repetitions and select the corresponding
shorter list. No assumption about a fixed collision pattern is needed. -/
namespace GraphCounts.While.Params
open Mark Mark.Joint Binary Decode
variable {X : Type} {C : Params X} {n c i : X → ℕ} {L : List (X → ℕ)}
variable {m f : X → ℕ → ℕ}

theorem dedup_large (L : List (X → ℕ)) (a : ∀ e ∈ L, C.Small e)
    (F : X → List ℕ → ℕ)
    (b : ∀ T : List (X → ℕ), (∀ e ∈ T, e ∈ L) → C.Large (fun z => F z (row T z))) :
    C.Large (fun z => F z (row L z).dedup) := by
  induction L generalizing F with
  | nil => simpa [row] using b [] (by simp)
  | cons d L ih =>
    have w := a d (by simp)
    have u : ∀ e ∈ L, C.Small e := fun e he => a e (by simp [he])
    have chk : C.Checks (fun z => d z ∈ row L z) := by
      simpa only [row,List.mem_map] using
        Checks.any L (fun z e => e z = d z) (fun e he => (u e he).eq w)
    have skip := ih u F (fun T sub => b T (fun e he => List.mem_cons_of_mem d (sub e he)))
    have keep := ih u (fun z l => F z (d z::l)) (by
      intro T sub
      apply b (d::T)
      simpa only [List.forall_mem_cons] using
        And.intro (show d ∈ d::L by simp) (show ∀ e ∈ T, e ∈ d::L from
          fun e he => List.mem_cons_of_mem d (sub e he)))
    have eq (z : X) : F z (row (d::L) z).dedup =
        if d z ∈ row L z then F z (row L z).dedup else F z (d z::(row L z).dedup) := by
      change F z (d z::row L z).dedup = _
      split
      · next h => rw [List.dedup_cons_of_mem h]
      · next h => rw [List.dedup_cons_of_notMem h]
    simp only [eq]
    exact chk.choose skip keep

theorem Cells.subset (u : C.Cells L m f) {T : List (X → ℕ)}
    (b : ∀ e ∈ T, e ∈ L) : C.Cells T m f :=
  ⟨fun e he => u.pos e (b e he),fun e he => u.len e (b e he),
   fun e he => u.mult e (b e he),fun e he => u.total e (b e he)⟩

theorem dedup_with {o : X → ℕ → ℕ} (g : C.Reads o) (a₀ : C.Small n) (v : C.Small c)
    (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (hc : ∀ z, c z ≤ n z) :
    C.Large (fun z => directDigit (o z) (n z) (c z) (stretchFactor (n z))
      (row L z).dedup (m z) (f z) (i z)) := by
  have w := ((Small.const C 2).mul (a₀.mul a₀)).succ
  exact dedup_large L u.len
    (fun z T => directDigit (o z) (n z) (c z) (stretchFactor (n z)) T (m z) (f z) (i z))
    (fun _ sub => digit_with g a₀ v w b (u.subset sub) s hc (fun _ => Nat.succ_pos _))

theorem dedup_digit (g : GraphTapePoly) (a₀ : C.Small n) (v : C.Small c)
    (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (hc : ∀ z, c z ≤ n z) :
    C.Large (fun z => directDigit a (n z) (c z) (stretchFactor (n z))
      (row L z).dedup (m z) (f z) (i z)) :=
  dedup_with (graph_reads C g) a₀ v b u s hc

end GraphCounts.While.Params
