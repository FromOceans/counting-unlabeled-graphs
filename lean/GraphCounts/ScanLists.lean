import GraphCounts.Enumeration

/-! Explicit candidate lists for raw boxes and histogram cells. -/
namespace GraphCounts.Enumeration
open Decode Decode.Row Mark.Joint

def boxes (k r : ℕ) : Enumeration (RawBox k r) :=
  let v := (fin k).pi fun _ => fin (r+1)
  let w := (fin k).pi fun _ => fin (r*r+1)
  v.prod (v.prod (v.prod ((fin k).pi fun _ => w)))

theorem boxes_length (k r : ℕ) : (boxes k r).data.length = boxBound k r := by
  rw [length]
  simp [RawBox,boxBound]

def labels (L : List ℕ) : Enumeration ↥L.toFinset where
  data := L.dedup.attach.map (fun x => ⟨x.val,List.mem_toFinset.mpr (List.mem_dedup.mp x.property)⟩)
  unique := by
    apply List.Nodup.map _ (List.nodup_dedup _).attach
    intro x y h
    exact Subtype.ext (congrArg Subtype.val h)
  complete := by
    intro x
    exact List.mem_map.mpr ⟨⟨x.val,List.mem_dedup.mpr (List.mem_toFinset.mp x.property)⟩,List.mem_attach _ _,rfl⟩

def cells (L : List ℕ) (n : ℕ) : Enumeration (Index L n) :=
  (fin (n.choose 2+1)).prod ((labels L).pi fun d => (fin (n+1)).prod (fin (d.val*n+1)))

theorem cells_length {L : List ℕ} {k n r : ℕ} (hn : n ≤ r) (hl : L.length ≤ k)
    (hd : ∀ d ∈ L, d ≤ r) : (cells L n).data.length ≤ cellBound k r := by
  rw [length]
  exact index_card hn hl hd

theorem histogram_length {k : ℕ} (n : Fin k → ℕ) :
    (cells (marks n) (planSize n)).data.length ≤
      cellBound (2*k+2) (poolSize k (totalSize n)) :=
  cells_length ((planSize_le n).trans (Nat.le_add_right _ _)) (planMarks_length _ _)
    (fun d hd => (planMarks_le n d hd).trans (Nat.le_add_left _ _))

end GraphCounts.Enumeration
