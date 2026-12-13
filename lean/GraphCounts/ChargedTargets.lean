import GraphCounts.FamilyExtras

/-! Charge the two target filters and every retained family in one scan. -/
namespace GraphCounts.Builder
open Register Arithmetic Decode Decode.Row Decode.Row.Tables

def boxFee (k r : ℕ) :=
  let a := Enumeration.buildBoxes k r
  a.work+a.out.data.length+Filter.symFees k r

def scanBoxes (k r : ℕ) :=
  let a := Enumeration.buildBoxes k r
  let b := select (fun x : RawBox k r => ∀ i j, x.2.2.2 i j = x.2.2.2 j i)
    (fun x => let z := Filter.symmetry x; (z.ok,z.fee)) Filter.symmetry_ok a.out.data
  (b.1,a.work+a.out.data.length+b.2)

theorem scanBoxes_eq (k r : ℕ) :
    scanBoxes k r = ((Enumeration.symmetric k r).data,boxFee k r) := by
  simp only [scanBoxes,select_eq,boxFee,Filter.symFees,Enumeration.buildBoxes_eq,
    Enumeration.symmetric]

variable {c t K : ℕ} [NeZero K] (P : StaticPlan c t K) (n q d : ℕ)

def scanAccepted :=
  let b := scanBoxes (c+(K+K)) (groupBudget (d+1) K)
  let z := select (fun x => Filter.test P n q d (sizes x) (target x) = true)
    (fun x => (Filter.compile P).measure (Filter.environment K n q d (sizes x) (target x)))
    (fun _ => Iff.rfl) b.1
  (z.1,b.2+z.2)

theorem scanAccepted_eq :
    scanAccepted P n q d =
      ((Enumeration.accepted (Filter.test P n q d) (groupBudget (d+1) K)).data,
       boxFee (c+(K+K)) (groupBudget (d+1) K) + Filter.allFees P n q d) := by
  simp only [scanAccepted,scanBoxes_eq,select_eq,Enumeration.accepted,
    Filter.allFees,Filter.fee]

def overhead :=
  let r := groupBudget (d+1) K
  retained (Filter.test P n q d) r +
    (boxFee (c+(K+K)) r + Filter.allFees P n q d) + bandsFee K (d+1)

def fullTargets (Z : ℕ) :=
  let a := scanAccepted P n q d
  let z := fold (fun b => scanFamily (sizes b.val) (target b.val) Z) a.1
  (z.1,z.2+a.2+bandsFee K (d+1))

theorem fullTargets_eq (Z : ℕ) :
    fullTargets P n q d Z =
      let z := targets (Filter.test P n q d) (groupBudget (d+1) K) Z
      (z.1,z.2+overhead P n q d) := by
  let r := groupBudget (d+1) K
  let f := Filter.test P n q d
  have h := fold_extra (fun b : Accepted f r => scanFamily_eq (sizes b.val) (target b.val) Z)
    (Enumeration.accepted f r).data
  rw [Enumeration.sum] at h
  simp only [fullTargets,scanAccepted_eq]
  rw [h]
  simp only [targets,overhead,retained,f,r,add_assoc]

end GraphCounts.Builder
