import GraphCounts.MergeCost

/-! Products over the fixed group index set and both cancellation steps.
The group scales and the common correction factor are supplied as inputs. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Decode Scalar

def fixedProd {α : Type} (f : α → Scalar) : List α → Scalar
  | [] => lit 1
  | i::is => bin .mul (f i) (fixedProd f is)

theorem fixed_val {α : Type} (f : α → Scalar) (is : List α) :
    (fixedProd f is).val = (is.map (fun i => (f i).val)).prod := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [fixedProd,bin,Event.out,Op.eval,List.map_cons,List.prod_cons,ih]

theorem fixed_control {α ι : Type} {r : ι → ℕ} {f : ι → α → Scalar}
    (h : ∀ j, Controlled r (fun i => f i j)) (is : List α) :
    Controlled r (fun i => fixedProd (f i) is) := by
  induction is with
  | nil => exact constant 1
  | cons i is ih => exact (h i).bin ih .mul

variable {k : ℕ}

def normalizeRun (n c s : Fin k → ℕ) (N m Z : ℕ) :=
  let a := fixedProd (fun j => bin .mul (fact (lit (n j)))
    (power (lit (s j)) (lit (c j)))) (indices k)
  let b := fixedProd (fun j => fact (lit (n j))) (indices k)
  let t := bin .div (bin .mul (lit m) a) (fact (lit N))
  bin .div (bin .mul t (lit Z)) b

theorem normalize_out (n : Fin k → ℕ) (u : Target k) (m Z : ℕ) :
    (normalizeRun n u.cycles (fun j => groupScale (tagsFor n) j) (planSize n) m Z).val =
      m * normalization (tagsFor n) n u.cycles (indices k) / (planSize n).factorial *
        Z / vertexFactor n := by
  have e : (indices k).toFinset = Finset.univ := by ext; simp [indices]
  simp only [normalizeRun,bin,Event.out,Op.eval,fixed_val,fact,lit,power,normalization,vertexFactor]
  rw [← List.prod_toFinset _ (show (indices k).Nodup from List.nodup_finRange k),e,
    ← List.prod_toFinset _ (show (indices k).Nodup from List.nodup_finRange k),e]

structure NormalInput (k : ℕ) where
  r : ℕ
  n : Fin k → ℕ
  c : Fin k → ℕ
  s : Fin k → ℕ
  N : ℕ
  m : ℕ
  Z : ℕ
  hn : ∀ j, n j ≤ r
  hc : ∀ j, c j ≤ r
  hs : ∀ j, s j ≤ r
  hN : N ≤ r
  hm : m ≤ 2^(r*r)
  hZ : Z ≤ 2^r

theorem normalize_control (k : ℕ) : Controlled (NormalInput.r (k := k))
    (fun i => normalizeRun i.n i.c i.s i.N i.m i.Z) := by
  have n (j) := tiny fun i : NormalInput k => i.hn j
  have c (j) := tiny fun i : NormalInput k => i.hc j
  have s (j) := tiny fun i : NormalInput k => i.hs j
  have N := tiny (NormalInput.hN (k := k))
  have m := input (NatPolynomial.var.mul .var) (NormalInput.hm (k := k))
  have Z := input NatPolynomial.var (NormalInput.hZ (k := k))
  have a : Controlled (NormalInput.r (k := k)) (fun i => fixedProd
      (fun j => bin .mul (fact (lit (i.n j))) (power (lit (i.s j)) (lit (i.c j)))) (indices k)) :=
    fixed_control (f := fun (i : NormalInput k) j => bin .mul (fact (lit (i.n j)))
      (power (lit (i.s j)) (lit (i.c j)))) (fun j => (n j).fact.bin ((s j).pow (c j)) .mul) _
  have b := fixed_control (f := fun (i : NormalInput k) j => fact (lit (i.n j)))
    (fun j => (n j).fact) (indices k)
  exact (((m.bin a .mul).bin N.fact .div).bin Z .mul).bin b .div

noncomputable def familyRun (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k) (Z : ℕ) :=
  let m := mergeRun o n u
  let z := normalizeRun n u.cycles (fun j => groupScale (tagsFor n) j) (planSize n) m.1 Z
  (z.val,m.2 + cost z.log)

theorem family_out (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k) (Z : ℕ) :
    (familyRun o n u Z).1 = directFamilies o n u Z := by
  simp only [familyRun,normalize_out,merge_out,directFamilies]

end GraphCounts.Arithmetic
