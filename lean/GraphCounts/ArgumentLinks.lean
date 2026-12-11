import GraphCounts.TruthCells
import GraphCounts.Tableau

/-! Transport relation occurrences and variable assignments along coherent
coordinate bijections. Argument maps may repeat a variable. -/
namespace GraphCounts.Tableau
variable {m k : ℕ} (L : Links m k)
abbrev Role (k : ℕ) := Fin (k+1)

theorem link_self (i : Role k) : L.val i i = 1 := by
  have h := L.property i i i
  exact mul_right_cancel (h.trans (one_mul _).symm)

theorem link_comp (i j l : Role k) (x : Fin m) :
    L.val j l (L.val i j x) = L.val i l x := by
  exact congrArg (fun f : PermN m => f x) (L.property i j l)

variable {A V : Type}

/-- Store the occurrence at its own argument roles by pulling it back to storage. -/
def copyAt (storage occ : A → Role k) (rel : (A → Fin m) → Bool) (y : A → Fin m) :=
  rel (fun a => L.val (occ a) (storage a) (y a))

theorem copy_unique (storage occ : A → Role k) (rel : (A → Fin m) → Bool) :
    ∃! f : (A → Fin m) → Bool, ∀ x : A → Fin m,
      f (fun a => L.val (storage a) (occ a) (x a)) = rel x := by
  have back (i j : Role k) (x : Fin m) : L.val j i (L.val i j x) = x := by
    rw [link_comp,link_self]; rfl
  refine ⟨copyAt L storage occ rel,?_,?_⟩
  · intro x
    simp [copyAt,back]
  · intro f hf
    funext y
    simpa [back,copyAt] using hf (fun a => L.val (occ a) (storage a) (y a))

def extendArgs (vars : V → Role k) (occ : A → Role k) (arg : A → V)
    (x : V → Fin m) (a : A) := L.val (vars (arg a)) (occ a) (x (arg a))

theorem args_unique (vars : V → Role k) (occ : A → Role k) (arg : A → V) (x : V → Fin m) :
    ∃! y : A → Fin m, ∀ a, L.val (vars (arg a)) (occ a) (x (arg a)) = y a := by
  exact ⟨extendArgs L vars occ arg x,fun _ => rfl,fun _ h => funext fun a => (h a).symm⟩

theorem copy_on_args (base : Role k) (vars : V → Role k) (storage occ : A → Role k)
    (arg : A → V) (rel : (A → Fin m) → Bool) (x : V → Fin m) :
    copyAt L storage occ rel
      (extendArgs L vars occ arg (fun v => L.val base (vars v) (x v))) =
      rel (fun a => L.val base (storage a) (x (arg a))) := by
  simp [copyAt,extendArgs,link_comp]

theorem link_equality (base i j : Role k) (x y : Fin m) :
    L.val i j (L.val base i x) = L.val base j y ↔ x = y := by
  rw [link_comp]
  exact (L.val base j).injective.eq_iff

/-- A guarded universal sentence over variable and occurrence positions
has exactly the common-domain semantics, including all equality atoms. -/
theorem guarded_iff {I : Type} (Ar : I → Type) (base : Role k) (vars : V → Role k)
    (storage occ : ∀ i, Ar i → Role k) (arg : ∀ i, Ar i → V)
    (rel : ∀ i, (Ar i → Fin m) → Bool)
    (allow : (I → Bool) → (V → V → Prop) → Prop) :
    (∀ (v : V → Fin m) (y : ∀ i, Ar i → Fin m),
      (∀ i a, L.val (vars (arg i a)) (occ i a) (v (arg i a)) = y i a) →
      allow (fun i => copyAt L (storage i) (occ i) (rel i) (y i))
        (fun a b => L.val (vars a) (vars b) (v a) = v b)) ↔
    ∀ x : V → Fin m, allow
      (fun i => rel i (fun a => L.val base (storage i a) (x (arg i a))))
      (fun a b => x a = x b) := by
  have canonical (x : V → Fin m) :
      (fun a b => L.val (vars a) (vars b) (L.val base (vars a) (x a)) =
        L.val base (vars b) (x b)) = (fun a b => x a = x b) :=
    funext fun _ => funext fun _ => propext (link_equality L _ _ _ _ _)
  constructor
  · intro h x
    let v := fun a => L.val base (vars a) (x a)
    have hh := h v (fun i => extendArgs L vars (occ i) (arg i) v) (fun _ _ => rfl)
    simpa only [v,copy_on_args,canonical] using hh
  · intro h v y guard
    let x := fun a => (L.val base (vars a)).symm (v a)
    have hv : v = fun a => L.val base (vars a) (x a) :=
      funext fun a => ((L.val base (vars a)).apply_symm_apply (v a)).symm
    have hy : y = fun i => extendArgs L vars (occ i) (arg i) v :=
      funext fun i => funext fun a => (guard i a).symm
    rw [hy,hv]
    simpa only [copy_on_args,canonical] using h x

end GraphCounts.Tableau
