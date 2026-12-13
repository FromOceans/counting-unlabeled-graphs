import GraphCounts.MarkCache

/-! An instrumented builder for joint programs. The second projection
charges plan arithmetic, shifted tables, offsets and leaf addresses. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Finset

def material {α : Type*} {k : ℕ} (f : Fin k → α) : Fin k → α :=
  let xs := Array.ofFn f
  fun i => xs[i.val]'(by simp [xs])

theorem material_eq {α : Type*} {k : ℕ} (f : Fin k → α) : material f = f := by
  funext i
  simp [material]

def prepared : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Code ℕ Unit × ℕ
  | [],n,c,_,_ =>
    let w := material fun j : Fin (2*(n-c)+1) => (address (n-c) j).val
    ((weightCode n (n-c)).rewire (fun i => .slot (w i)),leafFees n c)
  | d::L,n,c,m,f =>
    let p := Mark.Plan.make n c d
    let rows := material fun i : Fin (p.B+1) =>
      let N := pointN n c d i
      let C := (pointC n c d i).val
      let cache := markCache d c C f L
      let q := prepared L N.val C m (markRead cache)
      (q.1,(cost N.log + cost (pointC n c d i).log) + (markFee cache + q.2))
    let children := tab (p.B+1) fun i => (rows i).1
    (children.seq (refineCode p (c-m d) (d*c-f d)),
      (cost (origin n c d).log + cost (nodeTrace c d p.B (m d) (f d))) + ∑ i, (rows i).2)

theorem prepared_eq (L : List ℕ) (n c : ℕ) (m f g : ℕ → ℕ) (h : ∀ e ∈ L, f e = g e) :
    (prepared L n c m f).1 = jointCode L n c m g := by
  induction L generalizing n c f g with
  | nil =>
    simp only [prepared,jointCode,material_eq,address_val]
  | cons d L ih =>
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp h
    simp only [prepared,jointCode,material_eq,pointN_val,pointC_val,a]
    congr 2
    funext i
    apply ih
    intro e he
    rw [markRead_eq he]
    simp only [shift,t e he]

theorem prepared_code (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (prepared L n c m f).1 = jointCode L n c m f :=
  prepared_eq _ _ _ _ _ _ (fun _ _ => rfl)

end GraphCounts.Register.Code
