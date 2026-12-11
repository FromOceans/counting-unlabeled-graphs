import GraphCounts.ArgumentLinks

/-! Binary tables encoding permutations, and triangle constraints for their composition. -/
namespace GraphCounts.Tableau
open Finset
variable {m k : ℕ}
abbrev Binary (m : ℕ) := Finset (Fin m × Fin m)

def graphOf (p : PermN m) : Binary m := univ.image (fun x => (x,p x))

theorem graph_mem (p : PermN m) (x y : Fin m) : (x,y) ∈ graphOf p ↔ p x = y := by
  simp [graphOf]

def Matching (s : Binary m) := s.card = m ∧
  Set.InjOn Prod.fst (s : Set (Fin m × Fin m)) ∧ Set.InjOn Prod.snd (s : Set (Fin m × Fin m))

theorem graph_matching (p : PermN m) : Matching (graphOf p) := by
  refine ⟨?_,?_,?_⟩
  · rw [graphOf,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,
      Fintype.card_fin]
  · rintro ⟨x,y⟩ hx ⟨a,b⟩ ha e
    exact Prod.ext e ((graph_mem p x y).mp hx ▸ (graph_mem p a b).mp ha ▸ congrArg p e)
  · rintro ⟨x,y⟩ hx ⟨a,b⟩ ha e
    exact Prod.ext (p.injective (((graph_mem p x y).mp hx).trans
      (e.trans ((graph_mem p a b).mp ha).symm))) e

theorem matching_iff (s : Binary m) : Matching s ↔ ∃! p : PermN m, s = graphOf p := by
  constructor
  · rintro ⟨hc,hl,hr⟩
    have bij (f : Fin m × Fin m → Fin m) (h : Set.InjOn f ↑s) :
        Function.Bijective (fun a : ↥s => f a.val) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨fun x y he => Subtype.ext (h x.property y.property he),by simpa using hc⟩
    let left := Equiv.ofBijective _ (bij Prod.fst hl)
    let right := Equiv.ofBijective _ (bij Prod.snd hr)
    let p := left.symm.trans right
    have hp (a : ↥s) : p a.val.1 = a.val.2 := by
      change right (left.symm (left a)) = right a
      rw [Equiv.symm_apply_apply]
    have eq : s = graphOf p := by
      ext ⟨x,y⟩
      rw [graph_mem]
      constructor
      · exact fun h => hp ⟨(x,y),h⟩
      · intro h
        let a := left.symm x
        have e : a.val.1 = x := left.apply_symm_apply x
        have ee : a.val = (x,y) := Prod.ext e ((hp a).symm.trans ((congrArg p e).trans h))
        exact ee ▸ a.property
    refine ⟨p,eq,?_⟩
    intro q hq
    apply Equiv.ext
    intro x
    exact (graph_mem q x (p x)).mp (hq ▸ eq ▸ (graph_mem p x _).mpr rfl)
  · rintro ⟨p,rfl,_⟩
    exact graph_matching p

def Triangles (s : Role k → Role k → Binary m) :=
  ∀ i j l x y z, (x,y) ∈ s i j → (y,z) ∈ s j l → (x,z) ∈ s i l

theorem graphs_coherent (p : Role k → Role k → PermN m) :
    Triangles (fun i j => graphOf (p i j)) ↔ ∀ i j l, p j l * p i j = p i l := by
  simp only [Triangles,graph_mem]
  constructor
  · intro h i j l
    apply Equiv.ext
    intro x
    exact (h i j l x _ _ rfl rfl).symm
  · rintro h i j l x _ _ rfl rfl
    exact (congrArg (fun f : PermN m => f x) (h i j l)).symm

def LinkTables (m k : ℕ) :=
  {s : Role k → Role k → Binary m // (∀ i j, Matching (s i j)) ∧ Triangles s}

noncomputable def graphEquiv (m k : ℕ) : Links m k ≃ LinkTables m k := by
  let f : Links m k → LinkTables m k := fun p =>
    ⟨fun i j => graphOf (p.val i j),
     ⟨fun i j => graph_matching _,(graphs_coherent p.val).mpr p.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q e
    apply Subtype.ext
    funext i j
    have h := congrFun (congrFun (congrArg Subtype.val e) i) j
    exact ((matching_iff _).mp (graph_matching (p.val i j))).unique rfl h
  · intro s
    have ex (i j) := ((matching_iff _).mp (s.property.1 i j)).exists
    choose p hp using ex
    have e : s.val = fun i j => graphOf (p i j) := funext fun i => funext (hp i)
    have ht := s.property.2
    rw [e] at ht
    exact ⟨⟨p,(graphs_coherent p).mp ht⟩,Subtype.ext e.symm⟩

theorem linkTables_card (m k : ℕ) : Nat.card (LinkTables m k) = m.factorial ^ k := by
  rw [← Nat.card_congr (graphEquiv m k),links_card]

end GraphCounts.Tableau
