import GraphCounts.BulkRecurrence

namespace GraphCounts.BitLayer.BulkDP
open Mark Decode Excess Finset
open scoped Classical

structure Menu (B : ℕ) (I : List ℕ) : Prop where
  unique : I.Nodup
  lower : ∀ i ∈ I, 2 ≤ i
  covers : ∀ i, 2 ≤ i → i ≤ B+4 → i ∈ I

variable {I L : List ℕ} {d k B : ℕ}

theorem field_list (L : List ℕ) (f : ℕ → ℕ) :
    field f (L : Shape) = (L.map f).sum := by
  have p : (L : Shape).toList.Perm L := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  exact (p.map f).sum_eq

theorem off_le {x : ℕ} (a : x ∈ L) : off x ≤ waste L := by
  induction L with
  | nil => simp at a
  | cons y L ih =>
    change off x ≤ off y+waste L
    rcases List.mem_cons.mp a with rfl|e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

theorem admissible (m : Menu B I) (L : List ℕ) :
    L ∈ lists k (d+k) 2 B ↔
    (L : Shape) ∈ (types (d+k) k).filter (allowed I B) ∧ L.Pairwise (· ≤ ·) := by
  rw [mem_lists,mem_filter,mem_types,allowed,field_list,Multiset.sum_coe,Multiset.coe_card]
  constructor
  · rintro ⟨l,s,u,r,w⟩
    refine ⟨⟨⟨fun x hx => lt_of_lt_of_le (by decide : 0 < 2) (u x hx),s,l⟩,
      fun x hx => ?_,w⟩,r⟩
    have a : off x ≤ B := (off_le (L := L) hx).trans w
    unfold off at a
    exact m.covers x (u x hx) (by omega)
  · rintro ⟨⟨⟨_,s,l⟩,u,w⟩,r⟩
    exact ⟨l,s,fun x hx => m.lower x (u x hx),r,w⟩

theorem from_list (d k : ℕ) (L : List ℕ) (h : L ∈ lists k (d+k) 2 B) :
    ((d+k).factorial / z L * 2^(energy L-k.choose 2))*2^k.choose 2 =
      number (L : Shape) * 2^(energy (L : Shape).toList + field (fun _ => 0) (L : Shape)) := by
  have p : (L : Shape).toList.Perm L := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  obtain ⟨l,s,u,_,_⟩ := (mem_lists _ _ _ _ _).mp h
  have a := Taper.extra_pairs L u
  have e : field (fun _ => 0) (L : Shape) = 0 := by
    rw [field_list]
    simp
  rw [e,add_zero,energy_perm p,number,z_perm p,Multiset.sum_coe,s,mul_assoc,
    ← pow_add,Nat.sub_add_cancel (show k.choose 2 ≤ energy L by rw [l] at a; omega)]

theorem correspondence (m : Menu B I) (d k : ℕ) :
    bulk d k B * 2^k.choose 2 = total I (d+k) k B (fun _ => 0) := by
  unfold bulk total term
  rw [sum_mul,← sum_filter]
  apply sum_bij (fun (L : List ℕ) _ => (L : Shape))
  · exact fun L h => ((admissible m L).mp h).1
  · intro L h R g e
    exact List.Perm.eq_of_sorted (fun _ _ _ _ x y => le_antisymm x y)
      ((admissible m L).mp h).2 ((admissible m R).mp g).2 (Multiset.coe_eq_coe.mp e)
  · intro R h
    refine ⟨R.sort (· ≤ ·),(admissible m _).mpr ⟨?_,Multiset.sort_sorted _ _⟩,
      Multiset.sort_eq _ _⟩
    rwa [Multiset.sort_eq]
  · exact from_list d k

end GraphCounts.BitLayer.BulkDP
