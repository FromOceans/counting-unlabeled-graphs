import GraphCounts.PrimeOrder

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

def short (n : ℕ) (L : List ℕ) (i : Fin 4) : Fin (n+1) :=
  ⟨min n (F (i.val+1) L),by omega⟩

theorem image_bound {α β γ : Type} [DecidableEq β] [Fintype γ] (A : Finset α)
    (f : α → β) (g : α → γ)
    (sound : ∀ a ∈ A, ∀ b ∈ A, g a = g b → f a = f b) :
    (A.image f).card ≤ Fintype.card γ := by
  have h (x : ↥(A.image f)) : ∃ a ∈ A, f a = x.val := mem_image.mp x.property
  choose p hp ep using h
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun x => g (p x))
  intro x y e
  apply Subtype.ext
  rw [← ep,← ep]
  exact sound _ (hp x) _ (hp y) e

variable {n B t : ℕ} {P Q L : List ℕ}

theorem past_prefix (e : BulkDP.order B = P ++ t::Q)
    (s : L.sum ≤ n) (a : ∀ i ∈ L, i ∈ P) : Past n (boundary t) L := by
  refine ⟨s,fun x hx => ?_⟩
  have z := past_order e (a x hx)
  exact ⟨by omega,z.2⟩

def vector (J : List ℕ) (L : List ℕ) := J.map (fun j => F j L)

theorem schedule_width (X : ℕ) (A : Finset (List ℕ))
    (e : BulkDP.order B = P ++ t::Q)
    (s : ∀ L ∈ A, L.sum ≤ n) (a : ∀ L ∈ A, ∀ i ∈ L, i ∈ P) :
    (A.image (vector ((t::Q) ++ [1]))).card ≤
      ((n+2)^(n/(X+1)) * (n+1)^(2*(bins X).card*((boundary t).length+1))) * (n+1)^4 := by
  let g := fun L => (key X n (boundary t) L,short n L)
  apply le_trans (image_bound _ _ g ?_)
  · rw [Fintype.card_prod,key_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  intro L h R k z
  have u := past_prefix e (s L h) (a L h)
  have v := past_prefix e (s R k) (a R k)
  apply List.map_congr_left
  intro j hj
  have l : 0 < j := by
    rcases List.mem_append.mp hj with b|b
    · have w := (BulkDP.order_menu B).lower j (by rw [e]; exact List.mem_append.mpr (.inr b))
      omega
    · simp at b; omega
  by_cases r : 4 < j
  · have p : j ∈ t::Q := by simpa [show j ≠ 1 by omega] using hj
    exact key_sound u v (X := X) (congrArg Prod.fst z) l (future_order e p r)
  · have w := congrArg Fin.val (congrFun (congrArg Prod.snd z) ⟨j-1,by omega⟩)
    have hL := (F_bounds j L l (fun _ h => (u.valid _ h).1)).2.trans u.size
    have hR := (F_bounds j R l (fun _ h => (v.valid _ h).1)).2.trans v.size
    simpa only [g,short,show j-1+1=j by omega,min_eq_right hL,min_eq_right hR] using w

end GraphCounts.BitLayer.OnePass.Cut
