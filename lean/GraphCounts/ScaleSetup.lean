import GraphCounts.TagSetup

/-! Charge group scales, all cell weights in the triangular matrix, the
merged size and the stretch factor. Tag values are read from the tag table. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint Finset
variable {k : ℕ}

def tagProdRun (n : Fin k → ℕ) (s : Finset ℕ) :=
  fixedProd (fun j => lit (if j ∈ s then tagsFor n j else 1)) (List.range k)

theorem tagProd_val (n : Fin k → ℕ) {s : Finset ℕ} (hs : s ⊆ range k) :
    (tagProdRun n s).val = tagProduct (tagsFor n) s := by
  have e : (range k).filter (fun j => j ∈ s) = s := by
    ext j
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hs h,h⟩⟩
  rw [tagProdRun,fixed_val,← List.prod_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [lit]
  rw [← Finset.prod_filter,e,tagProduct]

theorem tagProd_control {s : Finset ℕ} (hs : s ⊆ range k) :
    Controlled Setup.r (fun i : Setup k => tagProdRun i.n s) := by
  unfold tagProdRun
  apply fixed_control
  intro j
  by_cases h : j ∈ s
  · simp only [if_pos h]
    exact scalar (fun i : Setup k => (tag_le_scale i.n j (hs h)).trans i.hs)
  · simp only [if_neg h]
    exact constant 1

def scaleRun (n : Fin k → ℕ) (a : Fin k) := tagProdRun n ((range k).erase a.val)
def weightSetup (n : Fin k → ℕ) (a : Cell k) := tagProdRun n (retained a)

theorem scale_val (n : Fin k → ℕ) (a : Fin k) :
    (scaleRun n a).val = groupScale (tagsFor n) a := tagProd_val n (erase_subset _ _)

theorem weight_setup_val (n : Fin k → ℕ) (a : Cell k) :
    (weightSetup n a).val = cellWeight (tagsFor n) a := tagProd_val n (retained_sub a)

def sizeRun (n : Fin k → ℕ) :=
  fixedSum (fun j => bin .mul (scaleRun n j) (lit (n j))) (indices k)

def stretchRun (n : Fin k → ℕ) :=
  let x := sizeRun n
  bin .add (bin .mul (lit 2) (bin .mul x x)) (lit 1)

theorem size_val (n : Fin k → ℕ) : (sizeRun n).val = planSize n := by
  rw [sizeRun,fixedSum_val]
  simp only [bin,Event.out,Op.eval,scale_val,lit,planSize,mergedSize]

theorem stretch_val (n : Fin k → ℕ) :
    (stretchRun n).val = stretchFactor (planSize n) := by
  simp only [stretchRun,bin,Event.out,Op.eval,size_val,lit,stretchFactor]

theorem scale_control (j : Fin k) :
    Controlled Setup.r (fun i : Setup k => scaleRun i.n j) :=
  tagProd_control (erase_subset _ _)

theorem stretch_control (k : ℕ) :
    Controlled Setup.r (fun i : Setup k => stretchRun i.n) := by
  have x : Controlled Setup.r (fun i : Setup k => sizeRun i.n) :=
    fixedSum_bound (f := fun (i : Setup k) j => bin .mul (scaleRun i.n j) (lit (i.n j)))
      (fun j => (scale_control j).bin (scalar fun i : Setup k => i.hn j) .mul) _
  exact ((constant 2).bin (x.bin x .mul) .mul).bin (constant 1) .add

def setupFee (n : Fin k → ℕ) :=
  ((indices k).map fun j => (tagSetup n j).2).sum +
  ((indices k).map fun j => cost (scaleRun n j).log).sum +
  ((orderCells (triangle (indices k))).map fun a => cost (weightSetup n a).log).sum +
  cost (stretchRun n).log

theorem setup_bound (k : ℕ) : FeeBound Setup.r (fun i : Setup k => setupFee i.n) := by
  obtain ⟨A,hA,a⟩ := tags_bound k
  have s (j : Fin k) : FeeBound Setup.r (fun i : Setup k => cost (scaleRun i.n j).log) := by
    obtain ⟨P,hP,g⟩ := scale_control j
    exact ⟨P,hP,fun i => (g i).2⟩
  have w (j : Cell k) : FeeBound Setup.r (fun i : Setup k => cost (weightSetup i.n j).log) := by
    obtain ⟨P,hP,g⟩ := tagProd_control (retained_sub j)
    exact ⟨P,hP,fun i => (g i).2⟩
  obtain ⟨B,hB,b⟩ := fee_list (f := fun (i : Setup k) j => cost (scaleRun i.n j).log) s (indices k)
  obtain ⟨C,hC,c⟩ := fee_list (f := fun (i : Setup k) j => cost (weightSetup i.n j).log)
    w (orderCells (triangle (indices k)))
  obtain ⟨D,hD,d⟩ := stretch_control k
  exact ⟨_,((hA.add hB).add hC).add hD,fun i =>
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (a i) (b i)) (c i)) (d i).2⟩

end GraphCounts.Arithmetic
