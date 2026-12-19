import GraphCounts.FirstMachine
import GraphCounts.GuardMachine

/-! Generate the tuple reduction's prime labels and all size parameters.
The number of groups is fixed. The group sizes vary with the input. -/
namespace GraphCounts.While.Params
open Decode Finset Mark.Joint
variable {X Y : Type} {C : Params X} {k : ℕ} {n c : X → Fin k → ℕ}
variable {p : X → ℕ → ℕ}

theorem small_list (L : List Y) (f : X → Y → ℕ)
    (a : ∀ i, C.Small (fun z => f z i)) :
    C.Small (fun z => (L.map (f z)).sum) := by
  induction L with
  | nil => exact Small.const C 0
  | cons i L ih => simpa only [List.map_cons,List.sum_cons] using (a i).add ih

theorem small_sum (s : Finset Y) (f : X → Y → ℕ)
    (a : ∀ i, C.Small (fun z => f z i)) :
    C.Small (fun z => ∑ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Small.const C 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (a i).add ih

theorem small_prod (s : Finset Y) (f : X → Y → ℕ)
    (a : ∀ i, C.Small (fun z => f z i)) :
    C.Small (fun z => ∏ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Small.const C 1
  | @insert i s hi ih => simpa only [prod_insert hi] using (a i).mul ih

theorem base_small (a : ∀ i, C.Small (fun z => n z i)) :
    C.Small (fun z => planBase (n z)) := by
  have s := small_list (indices k) n a
  simp only [planBase,totalSize,pow_two]
  exact ((((Small.const C 2).mul (s.mul s)).succ.mul (Small.const C (2^k))).add s).add
    (Small.const C 2)

theorem tags_small (a : ∀ i, C.Small (fun z => n z i)) (j : ℕ) :
    C.Small (fun z => tagsFor (n z) j) :=
  (base_small (n := n) a).primeTag j

theorem group_small (a : ∀ i, C.Small (fun z => p z i)) (j : Fin k) :
    C.Small (fun z => groupScale (p z) j) :=
  small_prod ((range k).erase j.val) p a

theorem merged_small (a : ∀ i, C.Small (fun z => n z i)) :
    C.Small (fun z => planSize (n z)) :=
  small_list (indices k) (fun z i => groupScale (tagsFor (n z)) i * n z i)
    (fun i => (group_small (p := fun z => tagsFor (n z)) (tags_small (n := n) a) i).mul (a i))

theorem normalize_large (a : ∀ i, C.Small (fun z => n z i))
    (b : ∀ i, C.Small (fun z => c z i)) (w : ∀ i, C.Small (fun z => p z i))
    (L : List (Fin k)) :
    C.Large (fun z => normalization (p z) (n z) (c z) L) := by
  induction L with
  | nil => exact Large.const C 1
  | cons i L ih =>
    simp only [normalization,List.map_cons,List.prod_cons]
    exact ((a i).fact.mul ((group_small (p := p) w i).large.pow (b i))).mul ih

def candidates (n : X → Fin k → ℕ) : List (X → ℕ) :=
  (fun _ => 1) :: (fun _ => 2) ::
    ((indices k).map (fun i z => tagsFor (n z) i.val) ++
     (indices k).map (fun i z => groupScale (tagsFor (n z)) i))

theorem candidates_eq (n : X → Fin k → ℕ) (z : X) :
    (row (candidates n) z).dedup = planMarks k (tagsFor (n z)) := by
  simp only [row,candidates,List.map_cons,List.map_append,List.map_map,Function.comp_def,planMarks]

theorem candidates_small (a : ∀ i, C.Small (fun z => n z i)) :
    ∀ e ∈ candidates n, C.Small e := by
  intro e he
  simp only [candidates,List.mem_cons,List.mem_append,List.mem_map] at he
  rcases he with rfl | rfl | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · exact Small.const C 1
  · exact Small.const C 2
  · exact tags_small (n := n) a _
  · exact group_small (p := fun z => tagsFor (n z)) (tags_small (n := n) a) _

end GraphCounts.While.Params
