import GraphCounts.MatrixCheck

/-! All predicates of Target.accepts, with tags and weights supplied by
the schedule. The coverage score and cycle tests each pay for readMiss. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint
variable {k : ℕ}

def miss (q c f : ℕ) :=
  bin .div (bin .sub (bin .mul (lit q) (lit c)) (lit f)) (bin .sub (lit q) (lit 1))

theorem miss_val (q c f : ℕ) : (miss q c f).val = readMiss q c f := rfl

def score (p : ℕ → ℕ) (k c : ℕ) (f : ℕ → ℕ) :=
  fixedSum (fun i : Fin k => miss (p i) c (f (p i))) (indices k)

theorem score_val (p : ℕ → ℕ) (k c : ℕ) (f : ℕ → ℕ) :
    (score p k c f).val = coverageScore p k c f := by
  rw [score,fixedSum_val,coverageScore,
    ← Fin.sum_univ_eq_sum_range (fun i => readMiss (p i) c (f (p i)))]
  exact (Enumeration.fin k).sum _

def targetCheck (u : Target k) (p : ℕ → ℕ) (c e : ℕ) (m f : ℕ → ℕ) :=
  let g := Check.eq (score p k c f) (lit c)
  let b := Check.all (fun i => Check.eq (miss (p i.val) c (f (p i.val)))
    (lit (u.cycles i))) (indices k)
  let d := Check.all (fun i => Check.eq (lit (m (groupScale p i))) (lit (u.fixed i))) (indices k)
  g.both (b.both (d.both (matrixCheck u p c e (f 2))))

theorem target_ok (u : Target k) (p : ℕ → ℕ) (c e : ℕ) (m f : ℕ → ℕ) :
    (targetCheck u p c e m f).ok = true ↔ u.accepts p (indices k) c e m f := by
  simp only [targetCheck,Check.both,Bool.and_eq_true,Check.all_ok,matrix_ok,Check.eq,
    Check.test,score_val,lit,miss_val,decide_eq_true_eq,Target.accepts]
  simp [indices]

structure TargetInput (k : ℕ) where
  r : ℕ
  u : Target k
  p : ℕ → ℕ
  c : ℕ
  e : ℕ
  m : ℕ → ℕ
  f : ℕ → ℕ
  hc : c ≤ r
  he : e ≤ r
  hp : ∀ i : Fin k, p i ≤ r
  hf : ∀ i : Fin k, f (p i) ≤ r
  hm : ∀ i : Fin k, m (groupScale p i) ≤ r
  htwo : f 2 ≤ r
  hw : ∀ a : Cell k, cellWeight p a ≤ r
  hcycles : ∀ i, u.cycles i ≤ r
  hfixed : ∀ i, u.fixed i ≤ r
  hmatrix : ∀ a b, u.matrix a b ≤ r

theorem target_control (k : ℕ) :
    Check.Bounded (TargetInput.r (k := k)) (fun i => targetCheck i.u i.p i.c i.e i.m i.f) := by
  have c := scalar (TargetInput.hc (k := k))
  have z (a : Fin k) : Controlled TargetInput.r
      (fun i : TargetInput k => miss (i.p a) i.c (i.f (i.p a))) := by
    have p := scalar (fun i : TargetInput k => i.hp a)
    have f := scalar (fun i : TargetInput k => i.hf a)
    exact ((p.bin c .mul).bin f .sub).bin (p.bin (constant 1) .sub) .div
  have s := fixedSum_bound (f := fun (i : TargetInput k) (a : Fin k) =>
    miss (i.p a) i.c (i.f (i.p a))) z (indices k)
  unfold targetCheck
  apply Check.Bounded.both (Check.test_bound _ s c)
  apply Check.Bounded.both
  · apply Check.all_bound
    intro a
    exact Check.test_bound _ (z a) (scalar fun i : TargetInput k => i.hcycles a)
  apply Check.Bounded.both
  · apply Check.all_bound
    intro a
    exact Check.test_bound _ (scalar fun i : TargetInput k => i.hm a)
      (scalar fun i : TargetInput k => i.hfixed a)
  exact matrix_bound (u := TargetInput.u) (p := TargetInput.p)
    (fun a b i => i.hmatrix a b) (fun a i => i.hw a) TargetInput.hc TargetInput.he TargetInput.htwo

end GraphCounts.Arithmetic
