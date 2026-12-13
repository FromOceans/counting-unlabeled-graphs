import GraphCounts.JointEvents

/-! Retain event lists through both histogram sums and the normalizations. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Decode Finset

def combine (x y : Scalar) : Scalar :=
  let e : Event := ⟨.add,x.val,y.val⟩
  ⟨e.out,x.log ++ y.log ++ [e]⟩

def sumEvents : List Scalar → Scalar
  | [] => Scalar.lit 0
  | x::xs => combine x (sumEvents xs)

theorem sum_account (l : List Scalar) :
    account (sumEvents l) = collect (l.map account) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumEvents,List.map_cons,collect,← ih,combine,account,Scalar.cost_append]
    simp [cost]

noncomputable def gatherEvents {ι : Type} (s : Finset ι) (f : ι → Scalar) :=
  sumEvents (s.toList.map f)

theorem gather_account {ι : Type} {s : Finset ι} {f : ι → Scalar} {g : ι → ℕ × ℕ}
    (h : ∀ i, account (f i) = g i) :
    account (gatherEvents s f) = gather s g := by
  rw [gatherEvents,sum_account,List.map_map,gather]
  have eq : account ∘ f = g := funext h
  rw [eq]

variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k)

def cellEvents (j : Cycles n) (i : HistogramIndex n) : Scalar :=
  let N := planSize n
  let t := stretchFactor N
  let z := jointEvents o (dilate t (marks n)) (t*N) j.val
    (multAt t (multiplicities i)) (sumAt t (sums i))
  let y := digitRun N j.val t (sums i 2) i.1.val z.val
  ⟨y.val,z.log ++ y.log⟩

theorem cell_account (j : Cycles n) (i : HistogramIndex n) :
    account (cellEvents o n j i) = atCell o n j i := by
  simp only [cellEvents,atCell,cellRun,← joint_account,account,Scalar.cost_append]

noncomputable def mergeEvents :=
  gatherEvents univ fun j : Cycles n => gatherEvents (chosen n u j) (cellEvents o n j)

theorem merge_account : account (mergeEvents o n u) = mergeRun o n u :=
  gather_account fun j => gather_account (cell_account o n j)

noncomputable def familyEvents (Z : ℕ) : Scalar :=
  let m := mergeEvents o n u
  let z := normalizeRun n u.cycles (fun j => groupScale (tagsFor n) j) (planSize n) m.val Z
  ⟨z.val,m.log ++ z.log⟩

theorem family_account (Z : ℕ) :
    account (familyEvents o n u Z) = familyRun o n u Z := by
  simp only [familyEvents,familyRun,← merge_account,account,Scalar.cost_append]

end GraphCounts.Arithmetic
