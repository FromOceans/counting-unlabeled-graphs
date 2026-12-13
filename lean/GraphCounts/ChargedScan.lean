import GraphCounts.WordReduction

/-! Run a charged Boolean predicate exactly once per element. The fee
includes rejected elements. The retained list preserves the original order. -/
namespace GraphCounts.Builder
variable {α : Type}

def scan (f : α → Bool × ℕ) : List α → List α × ℕ
  | [] => ([],0)
  | x::l =>
    let a := f x
    let b := scan f l
    (if a.1 then x::b.1 else b.1,a.2+b.2)

theorem scan_eq (f : α → Bool × ℕ) (l : List α) :
    scan f l = (l.filter (fun x => (f x).1),(l.map (fun x => (f x).2)).sum) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [scan,ih,List.filter_cons,List.map_cons,List.sum_cons]

def promote (p : α → Prop) (l : List α) (h : ∀ x ∈ l, p x) : List {x // p x} :=
  l.attach.map fun x => ⟨x.val,h _ x.property⟩

theorem promote_eq {p : α → Prop} {l m : List α} {h : ∀ x ∈ l, p x}
    {g : ∀ x ∈ m, p x} (e : l = m) : promote p l h = promote p m g := by subst m; rfl

def select (p : α → Prop) (f : α → Bool × ℕ) (h : ∀ x, (f x).1 = true ↔ p x)
    (l : List α) : List {x // p x} × ℕ :=
  let a := scan f l
  (promote p a.1 (by
    intro x hx
    rw [show a = _ from scan_eq f l] at hx
    exact (h x).mp (List.mem_filter.mp hx).2),a.2)

theorem select_eq [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → Bool × ℕ)
    (h : ∀ x, (f x).1 = true ↔ p x) (a : Enumeration α) :
    select p f h a.data = ((a.restrict p).data,∑ x, (f x).2) := by
  apply Prod.ext
  · apply promote_eq (g := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [scan_eq]
    have e : (fun x => (f x).1) = (fun x => decide (p x)) := by
      funext x
      exact Bool.eq_iff_iff.mpr ((h x).trans decide_eq_true_iff.symm)
    simp only [e]
    intro x hx
    rw [scan_eq] at hx
    exact (h x).mp (List.mem_filter.mp hx).2
  · simp only [select,scan_eq,a.sum]

end GraphCounts.Builder
