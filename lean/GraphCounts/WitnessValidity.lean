import GraphCounts.WitnessMatrix

/-! A bounded test for the image of the certificate encoding. Preserving
equality in both directions forces a total relation to be a permutation. -/
namespace GraphCounts.PairCert
noncomputable section
open scoped Classical
variable {n : ℕ}

def valid (w : Bits n) :=
  (∀ i, ∃ j, entry w false i j) ∧
  (∀ i, ¬ entry w true i i) ∧
  (∀ i j, entry w true i j → entry w true j i) ∧
  ∀ i j k l, entry w false i k → entry w false j l →
    (i = j ↔ k = l) ∧ (entry w true i j ↔ entry w true k l)

theorem valid_encode (x : Witness n) : valid (encode x) := by
  simp only [valid,perm_entry,graph_entry]
  refine ⟨fun i => ⟨_,rfl⟩,fun i => by simp [adj],fun _ _ => flip _,?_⟩
  rintro i j _ _ rfl rfl
  exact ⟨x.1.injective.eq_iff.symm, (stable _ _).mp x.2.property i j⟩

def graphOf (w : Bits n) : Graph n := fun e =>
  decide (∃ i j : Fin n, e.val = {i,j} ∧ entry w true i j)

theorem read_graph {w : Bits n} (u : valid w) (i j : Fin n) :
    adj (graphOf w) i j ↔ entry w true i j := by
  by_cases h : i = j
  · subst j; simp [adj,u.2.1]
  rw [adjacent _ h,graphOf,decide_eq_true_eq]
  refine ⟨?_,fun a => ⟨i,j,rfl,a⟩⟩
  rintro ⟨k,l,e,g⟩
  change ({i,j} : Finset (Fin n)) = {k,l} at e
  have a : i ∈ ({k,l} : Finset (Fin n)) := by rw [← e]; simp
  have b : j ∈ ({k,l} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  have t := u.2.2.1 k l g
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | assumption | contradiction

theorem range_iff (w : Bits n) : w ∈ Set.range encode ↔ valid w := by
  constructor
  · rintro ⟨x,rfl⟩; exact valid_encode x
  intro u
  choose f hf using u.1
  have inj : Function.Injective f := fun i j h =>
    (u.2.2.2 i j _ _ (hf i) (hf j)).1.mpr h
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have fixed : graphOf w ∈ MulAction.fixedBy (Graph n) p := by
    apply (stable p _).mpr
    intro i j
    rw [read_graph u,read_graph u]
    exact (u.2.2.2 i j _ _ (hf i) (hf j)).2
  refine ⟨⟨p,graphOf w,fixed⟩,ext (fun b i j => ?_)⟩
  cases b
  · rw [perm_entry]
    change f i = j ↔ _
    exact ⟨fun e => e ▸ hf i,fun a => (u.2.2.2 i i _ j (hf i) a).1.mp rfl⟩
  · rw [graph_entry]
    exact read_graph u i j

theorem valid_count (n : ℕ) :
    Nat.card {w : Bits n // valid w} = n.factorial * a n := by
  rw [← witness_card]
  exact Nat.card_congr ((Equiv.subtypeEquivRight (fun w => (range_iff w).symm)).trans
    (Equiv.ofInjective encode encode_injective).symm)

end
end GraphCounts.PairCert
