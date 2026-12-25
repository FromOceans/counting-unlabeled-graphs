import GraphCounts.RowMachine

/-! All tests in the concrete relation layout, including the empty
block and empty schema cases. -/
namespace GraphCounts.While.Params
open Decode Decode.Row Finset
variable {X : Type} {C : Params X} {m d q n : X → ℕ}
variable {c t K : ℕ} [NeZero K]
variable {s : X → Fin (c+(K+K)) → ℕ} {u : X → Target (c+(K+K))}

theorem radius_small (a : C.Small m) (b : C.Small q) (k : ℕ) :
    C.Small (fun z => radius (m z) (q z) k) :=
  a.add (b.succ.mul (Small.const C (2^k+2*k+4)))

theorem block_check (T : Tables c t K) (j : Fin t) (h : C.Small m) [∀ z, NeZero (m z)]
    (a : ∀ i, C.Small (fun z => s z i)) (b : C.TargetData u) :
    C.Checks (fun z => (T.scheme (m z)).checkBlock (s z) (u z) j = true) := by
  have w := h.common K
  let S := T.schema j
  let G := (T.layout 1).groups (some j)
  simp only [Scheme.checkBlock,Tables.scheme,Tables.layout,Layout.groups,
    rowCodes_card,decide_eq_true_eq]
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_))
  · apply Checks.onSet S
    intro l
    have r := band_machine l w h
    exact (prefix_check (n := s) a b _ r.1).and (prefix_check (n := s) a b _ r.2)
  · apply Checks.onSet G
    intro i
    exact ((radius_small h (b.cycles i) S.card).le w).and
      (row_test (n := s) a b h w S i _ _)
  · exact (small_sum G (fun z => (u z).cycles) b.cycles).eq
      (h.poly (Mark.Joint.NatPolynomial.var.pow S.card))
  · apply Checks.onSet G
    intro i
    apply Checks.onSet G
    intro l
    have v := (Small.const C (2*(S.card+1))).mul ((b.cycles i).mul (b.cycles l)).succ
    refine (v.le w.denom).and (((b.matrix i l).div (floor_small w h S)).eq ?_)
    by_cases e : i = l
    · simpa only [if_pos e] using b.cycles i
    · simpa only [if_neg e] using Small.const C 0

theorem scheme_check (T : Tables c t K) (h : C.Small m) [∀ z, NeZero (m z)]
    (a : ∀ i, C.Small (fun z => s z i)) (b : C.TargetData u) :
    C.Checks (fun z => (T.scheme (m z)).check (s z) (u z) = true) := by
  simp only [Scheme.check,decide_eq_true_eq,Layout.groups,Tables.layout]
  refine Checks.and ?_ ?_
  · apply Checks.onSet ((T.layout 1).groups none)
    intro i
    exact prefix_check (n := s) a b i (cutoff_small h i)
  · exact Checks.finite _ (fun j => block_check (s := s) T j h a b)

theorem parameter_small (v : C.Small n) (w : C.Small q) (h : C.Small d) (p : Parameter) :
    C.Small (fun z => p.get (n z) (q z) (d z)) := by
  cases p
  · exact v
  · exact w
  · exact h
  · exact h.succ
  · exact Small.const C 1

theorem static_check (P : StaticPlan c t K) (v : C.Small n) (w : C.Small q)
    (h : C.Small d) (a : ∀ i, C.Small (fun z => s z i)) (b : C.TargetData u) :
    C.Checks (fun z => P.test (n z) (q z) (d z) (s z) (u z) = true) := by
  simp only [StaticPlan.test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine (scheme_check (s := s) P.T h.succ a b).and (Checks.and (Checks.and ?_ ?_) ?_)
  · apply Checks.all
    intro p _
    exact ((b.matrix p.1 p.2.1).div (floor_small (h.succ.common K) h.succ p.2.2)).eq
      (Small.const C 0)
  · apply Checks.all
    intro p _
    exact (b.cycles p.1).eq (parameter_small v w h p.2)
  · apply Checks.all
    intro i _
    have g := b.cycles i
    exact (g.eq h.succ).and ((b.matrix i i).eq ((a i).add (g.mul (g.sub (Small.const C 1)))))

theorem static_filter (P : StaticPlan c t K) (v : C.Small n) (w : C.Small q)
    (h : C.Small d) : C.FilterData (fun z => P.test (n z) (q z) (d z)) := by
  intro Y D l e s' u' a b
  exact static_check (s := s') P (e.small v) (e.small w) (e.small h) a b

end GraphCounts.While.Params
