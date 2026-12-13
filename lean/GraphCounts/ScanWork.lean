import GraphCounts.ListWork

/-! Instantiate list construction costs for the two variable search spaces.
The coordinate labels are parameters of the construction. -/
namespace GraphCounts.Enumeration
open Built Decode Decode.Row Mark.Joint

def buildBoxes (k r : ℕ) :=
  let v := grid (fin k) (fun _ => digits (r+1))
  let w := grid (fin k) (fun _ => digits (r*r+1))
  v.cross (v.cross (v.cross (grid (fin k) fun _ => w)))

theorem buildBoxes_eq (k r : ℕ) : (buildBoxes k r).out = boxes k r := rfl

def boxWork (k r : ℕ) :=
  let v := gridCap k (r+1)
  let w := gridCap k (r*r+1)
  crossCap v (crossCap v (crossCap v (gridCap k w)))

theorem box_work_poly (k : ℕ) : NatPolynomial (boxWork k) := by
  have a := NatPolynomial.var
  have v := grid_poly k (a.add (.const 1))
  have w := grid_poly k ((a.mul a).add (.const 1))
  exact cross_poly v (cross_poly v (cross_poly v (grid_poly k w)))

theorem box_work_fit (k r : ℕ) : (buildBoxes k r).Fits (boxWork k r) := by
  have h : (fin k).data.length ≤ k := by simp [length]
  have v := grid_fit (g := fun _ : Fin k => digits (r+1)) h
    (Nat.succ_pos r) (fun _ => digits_fit (Nat.succ_pos _) le_rfl)
  have w := grid_fit (g := fun _ : Fin k => digits (r*r+1)) h
    (Nat.succ_pos (r*r)) (fun _ => digits_fit (Nat.succ_pos _) le_rfl)
  have hw := w.1.trans_le w.2.1
  exact v.cross (v.cross (v.cross (grid_fit
    (g := fun _ : Fin k => grid (fin k) fun _ => digits (r*r+1)) h hw (fun _ => w))))

def buildCells (L : List ℕ) (n : ℕ) :=
  (digits (n.choose 2+1)).cross (grid (labels L) fun d =>
    (digits (n+1)).cross (digits (d.val*n+1)))

theorem buildCells_eq (L : List ℕ) (n : ℕ) : (buildCells L n).out = cells L n := rfl

def cellWork (k r : ℕ) :=
  crossCap (r*r+1) (gridCap k (crossCap (r+1) (r*r+1)))

theorem cell_work_poly (k : ℕ) : NatPolynomial (cellWork k) := by
  have a := NatPolynomial.var
  have s := (a.mul a).add (.const 1)
  exact cross_poly s (grid_poly k (cross_poly (a.add (.const 1)) s))

theorem cell_work_fit {L : List ℕ} {n k r : ℕ} (hn : n ≤ r) (hl : L.length ≤ k)
    (hd : ∀ d ∈ L, d ≤ r) : (buildCells L n).Fits (cellWork k r) := by
  have h : (labels L).data.length ≤ k := by
    simp only [labels,List.length_map,List.length_attach]
    exact (List.dedup_sublist _).length_le.trans hl
  have z : 0 < crossCap (r+1) (r*r+1) := by unfold crossCap; omega
  apply Fits.cross (digits_fit (Nat.succ_pos _) (Nat.add_le_add_right (Mark.choose_bits hn) 1))
  apply grid_fit h z
  intro i
  have hi := hd i.val (List.mem_toFinset.mp i.property)
  exact (digits_fit (Nat.succ_pos _) (Nat.add_le_add_right hn 1)).cross
    (digits_fit (Nat.succ_pos _) (Nat.add_le_add_right (Nat.mul_le_mul hi hn) 1))

end GraphCounts.Enumeration
