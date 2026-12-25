import GraphCounts.PaddedScan

/-! Split a coordinate table at one fresh key. Both fields use zero
outside the domain, including the degenerate empty table. -/
namespace GraphCounts.While.Params
open Finset

abbrev DataAt (N d : ℕ) := Fin (N+1) × Fin (d*N+1)
abbrev Cube (N : ℕ) (S : Finset ℕ) := (d : ↥S) → DataAt N d.val

namespace Cube
variable {N d : ℕ} {S : Finset ℕ}

def read (x : Cube N S) (j : ℕ) : DataAt N j :=
  if h : j ∈ S then x ⟨j,h⟩ else (0,0)

def insertAt (v : DataAt N d) (x : Cube N S) : Cube N (insert d S) :=
  fun j => if e : j.val = d then e.symm ▸ v else read x j.val

@[simp] theorem at_key (v : DataAt N d) (x : Cube N S) :
    insertAt v x ⟨d,mem_insert_self d S⟩ = v := by simp [insertAt]

@[simp] theorem at_old (h : d ∉ S) (v : DataAt N d) (x : Cube N S) (j : ↥S) :
    insertAt v x ⟨j.val,mem_insert_of_mem j.property⟩ = x j := by
  have ne : j.val ≠ d := fun e => h (e ▸ j.property)
  simp [insertAt,ne,read,j.property]

def split (N : ℕ) (h : d ∉ S) :
    DataAt N d × Cube N S ≃ Cube N (insert d S) where
  toFun z := insertAt z.1 z.2
  invFun x := (x ⟨d,mem_insert_self d S⟩,fun j => x ⟨j.val,mem_insert_of_mem j.property⟩)
  left_inv := by
    intro z
    refine Prod.ext (at_key _ _) ?_
    funext j
    exact at_old h _ _ j
  right_inv := by
    intro x
    funext j
    rcases j with ⟨j,hj⟩
    rcases mem_insert.mp hj with rfl | hj'
    · exact at_key _ _
    · exact at_old h _ _ ⟨j,hj'⟩

def put (d a : ℕ) (f : ℕ → ℕ) := fun j => if j = d then a else f j
def mult (x : Cube N S) := fun j => (read x j).1.val
def total (x : Cube N S) := fun j => (read x j).2.val

theorem put_eq (v : DataAt N d) (x : Cube N S) :
    mult (insertAt v x) = put d v.1.val (mult x) ∧
    total (insertAt v x) = put d v.2.val (total x) := by
  constructor <;> funext j <;> by_cases e : j = d
  all_goals first | subst j; simp [mult,total,put,read] | skip
  all_goals by_cases h : j ∈ S <;> simp [mult,total,put,read,insertAt,e,h]

def tally (N : ℕ) (S : Finset ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) :=
  ∑ x : Cube N S, F (mult x) (total x)

theorem empty (N : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) :
    tally N ∅ F = F (fun _ => 0) (fun _ => 0) := by
  rw [tally,Fintype.sum_unique]
  rfl

theorem fresh (N : ℕ) (h : d ∉ S) (F : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) :
    tally N (insert d S) F =
      ∑ i : Fin (N+1), ∑ j : Fin (d*N+1),
        tally N S (fun m f => F (put d i.val m) (put d j.val f)) := by
  unfold tally
  rw [← (split N h).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  change F (mult (insertAt (i,j) x)) (total (insertAt (i,j) x)) = _
  rw [(put_eq (i,j) x).1,(put_eq (i,j) x).2]

end Cube
end GraphCounts.While.Params
