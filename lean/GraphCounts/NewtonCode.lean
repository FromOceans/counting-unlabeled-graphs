import GraphCounts.LinearCode

/-! One straight-line program per degree and origin. Each new row refers to
the previous registers. No branch of the program depends on the data. -/
namespace GraphCounts.Register.Code
open Arithmetic
variable {k : ℕ}

def headCode (x k : ℕ) : Code (Fin (k+1) ⊕ Fin k) Unit :=
  binary .sub (get (.inl 0)) (linear x Nat.succ Sum.inr k)

def back (x k : ℕ) : Code (Fin (k+1) ⊕ Fin k) (Fin (k+1)) :=
  (headCode x k).keep.post
    (Fin.cases (.slot (.inr ())) (fun i => .slot (.inl (.inr i))))

theorem back_val (x : ℕ) (v : Fin (k+1) → ℕ) (g : Fin k → ℕ) (r : ℕ → ℕ)
    (h : ∀ i, g i = r i.val) :
    ((back x k).run (Sum.elim v g)).1 =
      Fin.cases (v 0 - (dot x Nat.succ r k).1) g := by
  have e := (linear_model x Nat.succ Sum.inr (Sum.elim v g) r h k le_rfl).val
  rw [back,post_run,keep_run]
  funext i
  cases i using Fin.cases with
  | zero =>
    change (headCode x k).out (Sum.elim v g) = v 0 - (dot x Nat.succ r k).1
    rw [headCode,binary_out,e]; rfl
  | succ i => rfl

theorem back_cost (x : ℕ) (v : Fin (k+1) → ℕ) (g : Fin k → ℕ) (r : ℕ → ℕ)
    (h : ∀ i, g i = r i.val) :
    (back x k).costAt (Sum.elim v g) ≤
      cost (dot x Nat.succ r k).2 + (Event.mk .sub (v 0) (dot x Nat.succ r k).1).cost := by
  have e := linear_model x Nat.succ Sum.inr (Sum.elim v g) r h k le_rfl
  have eq : (back x k).costAt (Sum.elim v g) = (headCode x k).costAt (Sum.elim v g) := by
    simp only [costAt,back,post_run,keep_run]
  rw [eq,headCode,binary_cost,get_cost,zero_add,e.val]
  exact Nat.add_le_add e.work le_rfl

def newton (x : ℕ) : (D : ℕ) → Code (Fin (D+1)) (Fin (D+1))
  | 0 => .ret Src.slot
  | d+1 => ((forward (d+1)).seq (newton x d)).keep.seq (back x (d+1))

set_option maxHeartbeats 800000 in
theorem newton_spec (x D : ℕ) (f : ℕ → ℕ) (v : Fin (D+1) → ℕ) (hv : ∀ i, v i = f i.val) :
    ((newton x D).run v).1 = (fun i => (reconstruct x D f).1 i.val) ∧
      (newton x D).costAt v ≤ cost (reconstruct x D f).2 := by
  induction D generalizing f with
  | zero =>
    refine ⟨?_,le_rfl⟩
    funext i
    have e : i = 0 := by apply Fin.ext; simp
    subst i
    exact hv 0
  | succ d ih =>
    let a := cacheRow (d+1) (delta f)
    let p := (forward (d+1)).seq (newton x d)
    let r := cacheRow (d+1) (reconstruct x d a).1
    have e := forward_val f v hv
    have u := ih a ((forward (d+1)).run v).1 (fun i => congrFun e i)
    have h (i : Fin (d+1)) : (p.run v).1 i = r i.val := by
      unfold p r
      rw [seq_run,cacheRow_eq _ i.isLt]
      exact congrFun u.1 i
    rw [newton,reconstruct]
    constructor
    · change ((p.keep.seq (back x (d+1))).run v).1 = _
      rw [seq_run,keep_run]
      simp only [back_val x v _ r h]
      funext i
      cases i using Fin.cases with
      | zero =>
        change v 0 - (dot x Nat.succ r (d+1)).1 = _
        rw [hv]; rfl
      | succ i => exact h i
    · have eq : p.keep.costAt v = p.costAt v := by simp only [costAt,keep_run]
      change (p.keep.seq (back x (d+1))).costAt v ≤ _
      rw [seq_cost,eq,keep_run]
      apply (Nat.add_le_add (le_refl _) (back_cost x v _ r h)).trans
      unfold p
      rw [seq_cost,forward_cost f v hv,hv]
      have w := u.2
      simp only [Fin.val_zero,cost,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at w ⊢
      unfold r a at *
      omega

end GraphCounts.Register.Code
