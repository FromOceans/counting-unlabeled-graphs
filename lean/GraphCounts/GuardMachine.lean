import GraphCounts.DedupMachine

/-! Extend the histogram result to arbitrary coordinates, including
inconsistent requests. A failed feasibility test certifies an empty cell. -/
namespace GraphCounts.While.Params
open Mark Mark.Joint Binary Decode Finset

def feasible (L : List ℕ) (c : ℕ) (m f : ℕ → ℕ) :=
  f 1 = c ∧ ∀ d ∈ L, m d ≤ c ∧ f d ≤ d*c

theorem cell_feasible {n c i : ℕ} {L : List ℕ} {m f : ℕ → ℕ}
    (h1 : 1 ∈ L) (pos : ∀ e ∈ L, 0 < e) (h : cell n c L m f i ≠ 0) :
    feasible L c m f := by
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hc,ht,_⟩ := (mem_filter.mp hp).2
  simp only [test,List.all_eq_true,decide_eq_true_eq] at ht
  have hc' : (shape p).parts.card = c := (shape_cycles p).symm.trans hc
  have hl : (shape p).parts.toList.length = c := by rw [Multiset.length_toList,hc']
  refine ⟨(ht 1 h1).2.symm.trans ((F_one _).trans hl),?_⟩
  intro d hd
  rw [← (ht d hd).1,← (ht d hd).2]
  refine ⟨(Multiset.count_le_card _ _).trans_eq hc',?_⟩
  rw [← hl]
  exact (F_bounds d _ (pos d hd) (fun x hx =>
    (shape p).parts_pos (Multiset.mem_toList.mp hx))).1

theorem cell_dedup (n c i : ℕ) (L : List ℕ) (m f : ℕ → ℕ) :
    cell n c L.dedup m f i = cell n c L m f i := by
  unfold cell
  congr 1
  ext p
  simp only [mem_filter,test,List.all_eq_true,List.mem_dedup]

variable {X : Type} {C : Params X} {n c i : X → ℕ} {L : List (X → ℕ)}
variable {m f : X → ℕ → ℕ}

theorem Cells.positive (u : C.Cells L m f) (z : X) :
    ∀ d ∈ row L z, 0 < d := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  exact u.pos e he z

theorem Cells.check (u : C.Cells L m f) (v : C.Small c) (s : C.Small (fun z => f z 1)) :
    C.Checks (fun z => feasible (row L z) (c z) (m z) (f z)) := by
  have b := Checks.all L
    (fun z e => m z (e z) ≤ c z ∧ f z (e z) ≤ e z*c z)
    (fun e he => ((u.mult e he).le v).and ((u.total e he).le ((u.len e he).mul v)))
  simpa only [feasible,row,List.forall_mem_map] using (s.eq v).and b

theorem cell_with {o : X → ℕ → ℕ} (g : C.Reads o)
    (ag : ∀ z, ∀ j ∈ allQueries (row L z).dedup (n z) (stretchFactor (n z)),
      o z j = GraphCounts.a j) (a₀ : C.Small n) (v : C.Small c)
    (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (r : C.Small (fun z => f z 1)) (hc : ∀ z, c z ≤ n z)
    (h1 : ∀ z, 1 ∈ row L z) (h2 : ∀ z, 2 ∈ row L z) :
    C.Large (fun z => cell (n z) (c z) (row L z) (m z) (f z) (i z)) := by
  classical
  have e := (u.check v r).choose (dedup_with g a₀ v b u s hc) (Large.const C 0)
  convert e using 1
  funext z
  dsimp only
  split
  · next ok =>
      rw [digit_eq,← cell_dedup]
      symm
      refine unweighted_correct _ _ (concrete_radix _).1 (concrete_radix _).2 (hc z)
        (List.nodup_dedup _) (List.mem_dedup.mpr (h1 z)) (List.mem_dedup.mpr (h2 z))
        ok.1 ?_ _ (fun j => ag z j.val (Finset.mem_biUnion.mpr
          ⟨⟨c z,Nat.lt_succ_of_le (hc z)⟩,Finset.mem_univ _,j.property⟩)) (i z)
      intro d hd
      have h := List.mem_dedup.mp hd
      exact ⟨u.positive z d h,ok.2 d h⟩
  · next bad =>
      by_contra he
      exact bad (cell_feasible (h1 z) (u.positive z) he)

theorem cell_total (g : GraphTapePoly) (a₀ : C.Small n) (v : C.Small c)
    (b : C.Small i) (u : C.Cells L m f) (s : C.Small (fun z => f z 2))
    (r : C.Small (fun z => f z 1)) (hc : ∀ z, c z ≤ n z)
    (h1 : ∀ z, 1 ∈ row L z) (h2 : ∀ z, 2 ∈ row L z) :
    C.Large (fun z => cell (n z) (c z) (row L z) (m z) (f z) (i z)) :=
  cell_with (graph_reads C g) (fun _ _ _ => rfl) a₀ v b u s r hc h1 h2

end GraphCounts.While.Params
