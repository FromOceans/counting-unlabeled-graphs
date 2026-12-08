import GraphCounts.TargetSum

/-! Finite enumeration of all realizable statistics at bounded group sizes. -/
namespace GraphCounts.Decode.Row
open Finset Mark Mark.Joint

abbrev RawBox (k r : ℕ) :=
  (Fin k → Fin (r+1)) × (Fin k → Fin (r+1)) × (Fin k → Fin (r+1)) ×
    (Fin k → Fin k → Fin (r*r+1))

abbrev Box (k r : ℕ) :=
  {b : RawBox k r // ∀ i j, b.2.2.2 i j = b.2.2.2 j i}

variable {k r : ℕ}

def sizes (b : Box k r) (i : Fin k) := (b.val.1 i).val

def target (b : Box k r) : Target k where
  cycles i := (b.val.2.1 i).val
  fixed i := (b.val.2.2.1 i).val
  matrix i j := (b.val.2.2.2 i j).val
  symm i j := congrArg Fin.val (b.property i j)

theorem box_injective : Function.Injective (fun b : Box k r => (sizes b,target b)) := by
  intro a b h
  have hs := congrArg Prod.fst h
  have ht : target a = target b := congrArg Prod.snd h
  apply Subtype.ext
  refine Prod.ext (funext fun i => Fin.ext (congrFun hs i)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact funext fun i => Fin.ext (congrArg (fun u : Target k => u.cycles i) ht)
  · exact funext fun i => Fin.ext (congrArg (fun u : Target k => u.fixed i) ht)
  · exact funext fun i => funext fun j =>
      Fin.ext (congrArg (fun u : Target k => u.matrix i j) ht)

def boxBound (k r : ℕ) :=
  (r+1)^k * ((r+1)^k * ((r+1)^k * ((r*r+1)^k)^k))

theorem box_poly (k : ℕ) : NatPolynomial (boxBound k) := by
  have v := NatPolynomial.var
  have a := (v.add (.const 1)).pow k
  exact a.mul (a.mul (a.mul ((((v.mul v).add (.const 1)).pow k).pow k)))

theorem box_card (k r : ℕ) : Fintype.card (Box k r) ≤ boxBound k r := by
  apply (Fintype.card_le_of_injective (fun b : Box k r => b.val) Subtype.val_injective).trans
  simp [RawBox,boxBound]

theorem length_bound (L : List ℕ) (h : ∀ x ∈ L, 0 < x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp h
    have := ih hl
    rw [List.sum_cons,List.length_cons]
    omega

theorem box_complete (n : Fin k → ℕ) (u : Target k) (hn : ∀ i, n i ≤ r)
    (R : Fin k → Shape) (h : R ∈ u.families n) :
    ∃ b : Box k r, sizes b = n ∧ target b = u := by
  obtain ⟨hv,hu⟩ := (u.family_iff R).mp h
  have pos (i) : ∀ x ∈ lists R i, 0 < x :=
    fun x hx => (hv i).1 x (Multiset.mem_toList.mp hx)
  have sum (i) : (lists R i).sum ≤ r := by simpa [lists,(hv i).2] using hn i
  have len (i) := (length_bound _ (pos i)).trans (sum i)
  have hc (i) : u.cycles i ≤ r := (hu.1 i) ▸ len i
  have hf (i) : u.fixed i ≤ r := by
    rw [← hu.2.1 i]
    exact (List.count_le_length).trans (len i)
  have hg (i j) : u.matrix i j ≤ r*r := by
    rw [← hu.2.2 i j]
    exact (G_bound _ _ (pos i) (pos j)).trans (Nat.mul_le_mul (sum i) (sum j))
  let b : RawBox k r := (fun i => ⟨n i,Nat.lt_succ_of_le (hn i)⟩,
    fun i => ⟨u.cycles i,Nat.lt_succ_of_le (hc i)⟩,
    fun i => ⟨u.fixed i,Nat.lt_succ_of_le (hf i)⟩,
    fun i j => ⟨u.matrix i j,Nat.lt_succ_of_le (hg i j)⟩)
  exact ⟨⟨b,fun i j => Fin.ext (u.symm i j)⟩,rfl,rfl⟩

variable (rows : Finset ℕ) (accept : (Fin k → ℕ) → Target k → Bool)

abbrev Accepted (r : ℕ) := {b : Box k r // accept (sizes b) (target b) = true}

theorem accepted_card (r : ℕ) : Fintype.card (Accepted accept r) ≤ boxBound k r :=
  (Fintype.card_le_of_injective (fun b : Accepted accept r => b.val)
    Subtype.val_injective).trans (box_card k r)

theorem accepted_iff (r : ℕ) (g : ↥rows → Fin k) :
    (∃ b : Accepted accept r, Matches rows (sizes b.val) (target b.val) g) ↔
      ∃ n u, (∀ i, n i ≤ r) ∧ accept n u = true ∧ Matches rows n u g := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,_,fun i => Nat.le_of_lt_succ (b.val.val.1 i).isLt,b.property,h⟩
  · rintro ⟨n,u,hn,ha,h⟩
    obtain ⟨b,rfl,rfl⟩ := box_complete n u hn (assignmentShapes rows g)
      ((u.family_iff _).mpr h)
    exact ⟨⟨b,ha⟩,h⟩

theorem count_box (r : ℕ)
    (cover : ∀ b : Accepted accept r, ∀ R ∈ (target b.val).families (sizes b.val),
      Partitions rows R)
    (v : ↥(menuQueries (fun b : Accepted accept r => sizes b.val)) → ℕ)
    (hv : ∀ q, v q = a q.val) :
    countMenu rows (fun b : Accepted accept r => sizes b.val) (fun b => target b.val) v =
      Nat.card {g : ↥rows → Fin k // ∃ n u, (∀ i, n i ≤ r) ∧
        accept n u = true ∧ Matches rows n u g} := by
  rw [countMenu_correct rows _ _ (fun _ _ e => Subtype.ext (box_injective e)) cover v hv]
  exact Nat.card_congr (Equiv.subtypeEquivRight (accepted_iff rows accept r))

end GraphCounts.Decode.Row
