import GraphCounts.SparseBlockRank

namespace GraphCounts.BitLayer.Sparse
variable {G H I : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq I] [DecidableEq H]

theorem subimage_two {g : I → G} {f : G →+ H} {p : I} (a : Pivot g f p)
    {M : AddSubgroup G} (le : M ≤ span g) (nz : ¬ M ≤ f.ker) :
    Nat.card (M.map f) = 2 := by
  have pair (x : G) (hx : x ∈ M) : f x = 0 ∨ f x = f (g p) := by
    rcases cosets g f p (le hx) with u|u
    · exact .inl (AddMonoidHom.mem_ker.mp (step_zero a u))
    · have e := AddMonoidHom.mem_ker.mp (step_zero a u)
      rw [map_sub,sub_eq_zero] at e
      exact .inr e
  have mem : f (g p) ∈ M.map f := by
    by_contra h
    apply nz
    intro x hx
    exact (pair x hx).resolve_right (fun e => h ⟨x,hx,e⟩)
  let y : M.map f := ⟨f (g p),mem⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨0,y,fun e => a.nz (congrArg Subtype.val e.symm),Set.eq_univ_of_forall ?_⟩
  rintro ⟨_,x,hx,rfl⟩
  rcases pair x hx with u|u
  · exact Set.mem_insert_iff.mpr (.inl (Subtype.ext u))
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext u))

variable {D t : ℕ}

theorem stage_size_le (L : AddSubgroup (Vec D t)) (b : ℕ) :
    sizeLog (stage L (b+1)) ≤ sizeLog (stage L b) :=
  Nat.log_mono_right (AddSubgroup.card_le_of_le (stage_le _ (Nat.le_succ _)))

theorem single_drop {g : I → Vec D t} {f : Vec D t →+ H} {p : I}
    (a : Pivot g f p) {j : ℕ} (stop : stage (span g) (j+1) ≤ f.ker) :
    ∃ c ≤ j, ∀ b, rankAt (span g) b = rankAt (span (step g f p)) b + if c = b then 1 else 0 := by
  classical
  let L := span g
  let K := span (step g f p)
  let P := fun b => ¬ stage L b ≤ f.ker
  have p0 : P 0 := by
    unfold P
    rw [stage_zero]
    exact fun h => a.nz (h (generated g p))
  let c := Nat.findGreatest P j
  have pc : P c := Nat.findGreatest_spec (Nat.zero_le _) p0
  have index (b : ℕ) : sizeLog (stage L b) =
      sizeLog (stage K b) + if b ≤ c then 1 else 0 := by
    have eq : stage K b = stage L b ⊓ f.ker := by
      unfold K L
      rw [kernel a]
      ext x
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    rw [eq]
    split
    · next bc =>
      have nz : P b := fun h => pc ((stage_le L bc).trans h)
      have e := subimage_two a (M := stage L b) (fun _ hx => hx.1) nz
      unfold sizeLog
      rw [image_count _ f,e,mul_comm,Nat.log_mul_base (by decide) Nat.card_pos.ne']
    · next bc =>
      have u : stage L b ≤ f.ker := by
        by_cases bj : b ≤ j
        · exact not_not.mp (Nat.findGreatest_is_greatest (P := P) (lt_of_not_ge bc) bj)
        · exact (stage_le L (by omega : j+1 ≤ b)).trans stop
      rw [inf_eq_left.mpr u,add_zero]
  refine ⟨c,Nat.findGreatest_le _,?_⟩
  intro b
  change rankAt L b = rankAt K b + _
  have h := stage_size_le K b
  unfold rankAt
  rw [index,index]
  split_ifs <;> omega

end GraphCounts.BitLayer.Sparse
