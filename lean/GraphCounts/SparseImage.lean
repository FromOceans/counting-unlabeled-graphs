import GraphCounts.SparseRecover

/-! Count independent parity constraints by doubling the image group.
This avoids choosing a Smith basis for the current generators. -/
namespace GraphCounts.BitLayer.Sparse
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem image_count (L : AddSubgroup G) (f : G →+ H) :
    Nat.card L = Nat.card (L.map f) * Nat.card (L ⊓ f.ker : AddSubgroup G) := by
  have e (y : L.map f) : ∃ x ∈ L, f x = y.val := y.property
  choose s hs he using e
  let m : (L.map f) × (L ⊓ f.ker : AddSubgroup G) → L :=
    fun p => ⟨s p.1 + p.2.val,L.add_mem (hs _) p.2.property.1⟩
  have hm : Function.Bijective m := by
    constructor
    · rintro ⟨a,u⟩ ⟨b,v⟩ h
      have hv : s a + u.val = s b + v.val := congrArg Subtype.val h
      have hf := congrArg f hv
      rw [map_add,map_add,he,he,AddMonoidHom.mem_ker.mp u.property.2,
        AddMonoidHom.mem_ker.mp v.property.2,add_zero,add_zero] at hf
      have eq := Subtype.ext hf
      subst b
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hv))
    · rintro ⟨x,hx⟩
      let y : L.map f := ⟨f x,AddSubgroup.mem_map_of_mem f hx⟩
      have hk : x - s y ∈ f.ker := AddMonoidHom.mem_ker.mpr (by
        rw [map_sub,he]; exact sub_self _)
      exact ⟨(y,⟨x-s y,L.sub_mem hx (hs _),hk⟩),Subtype.ext (add_sub_cancel _ _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective m hm),Nat.card_prod]

def twice (H : Type) [AddCommGroup H] : H →+ H :=
  AddMonoidHom.id H + AddMonoidHom.id H

theorem doubling_bound [Finite G] [Finite H] {L K : AddSubgroup G} (f : G →+ H)
    (h : L ⊓ f.ker ≤ K) (d : ∀ x ∈ L, x+x ∈ K) :
    Nat.card L ≤ Nat.card K * Nat.card (twice H).ker := by
  have a : (L.map f).map (twice H) ≤ K.map f := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x+x,d x hx,map_add _ _ _⟩
  have e : Nat.card (L.map f) ≤ Nat.card (K.map f) * Nat.card (twice H).ker := by
    rw [image_count (L.map f) (twice H)]
    exact Nat.mul_le_mul (AddSubgroup.card_le_of_le a) (AddSubgroup.card_le_of_le inf_le_right)
  rw [image_count L f,image_count K f,mul_right_comm (Nat.card (K.map f))]
  exact Nat.mul_le_mul e (AddSubgroup.card_le_of_le (le_inf h inf_le_right))

end GraphCounts.BitLayer.Sparse
