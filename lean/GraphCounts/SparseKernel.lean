import GraphCounts.TwoSided

/-! Group-theoretic part of one-bit sampling for sparse binomial columns.
Independence of the generators is not assumed. -/
namespace GraphCounts.BitLayer.Sparse
variable {G H I : Type} [AddCommGroup G] [AddCommGroup H]

def span (g : I → G) := AddSubgroup.closure (Set.range g)

theorem generated (g : I → G) (i : I) : g i ∈ span g :=
  AddSubgroup.subset_closure (Set.mem_range_self i)

variable [DecidableEq I] [DecidableEq H]

def step (g : I → G) (f : G →+ H) (p i : I) : G :=
  if i = p then g p + g p else if f (g i) = 0 then g i else g i - g p

structure Pivot (g : I → G) (f : G →+ H) (p : I) : Prop where
  nz : f (g p) ≠ 0
  twice : f (g p) + f (g p) = 0
  values : ∀ i, f (g i) = 0 ∨ f (g i) = f (g p)

variable {g : I → G} {f : G →+ H} {p : I}

theorem step_le (g : I → G) (f : G →+ H) (p : I) :
    span (step g f p) ≤ span g := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  change step g f p i ∈ span g
  rw [step]
  split
  · exact (span g).add_mem (generated _ _) (generated _ _)
  split
  · exact generated _ _
  · exact (span g).sub_mem (generated _ _) (generated _ _)

theorem step_zero (a : Pivot g f p) : span (step g f p) ≤ f.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  change f (step g f p i) = 0
  rw [step]
  split
  · rw [map_add,a.twice]
  split
  · assumption
  · next h => rw [map_sub,(a.values i).resolve_left h,sub_self]

theorem cosets (g : I → G) (f : G →+ H) (p : I) {x : G} (h : x ∈ span g) :
    x ∈ span (step g f p) ∨ x-g p ∈ span (step g f p) := by
  let K := span (step g f p)
  have v : g p + g p ∈ K := by
    have t := generated (step g f p) p
    rwa [step,if_pos rfl] at t
  induction h using AddSubgroup.closure_induction with
  | mem x e =>
    obtain ⟨i,rfl⟩ := e
    by_cases b : i = p
    · exact .inr (by rw [b,sub_self]; exact K.zero_mem)
    have u := generated (step g f p) i
    rw [step,if_neg b] at u
    split at u
    · exact .inl u
    · exact .inr u
  | zero => exact .inl K.zero_mem
  | add x y _ _ u w =>
    rcases u with u|u <;> rcases w with w|w
    · exact .inl (K.add_mem u w)
    · exact .inr (by rw [add_sub_assoc]; exact K.add_mem u w)
    · exact .inr (by rw [add_comm x y,add_sub_assoc]; exact K.add_mem w u)
    · left
      have r := K.add_mem (K.add_mem u w) v
      rwa [show x-g p+(y-g p)+(g p+g p) = x+y by abel] at r
  | neg x _ u =>
    rcases u with u|u
    · exact .inl (K.neg_mem u)
    · right
      have r := K.sub_mem (K.neg_mem u) v
      rwa [show -(x-g p)-(g p+g p) = -x-g p by abel] at r

theorem kernel (a : Pivot g f p) :
    span (step g f p) = span g ⊓ f.ker := by
  refine le_antisymm (le_inf (step_le _ _ _) (step_zero a)) ?_
  intro x h
  rcases cosets g f p h.1 with u|u
  · exact u
  · have e := AddMonoidHom.mem_ker.mp (step_zero a u)
    rw [map_sub,AddMonoidHom.mem_ker.mp h.2,zero_sub,neg_eq_zero] at e
    exact (a.nz e).elim

end GraphCounts.BitLayer.Sparse
