import GraphCounts.CheckWitness

/-! Two Boolean matrices with no padding bits. The first specifies a
bijection and the second a symmetric, loop-free adjacency relation. -/
namespace GraphCounts.PairCert
open MulAction Mark.Joint
noncomputable section
open scoped Classical
variable {n : ℕ}

def width (n : ℕ) := n*n+n*n
theorem width_poly : NatPolynomial width :=
  (NatPolynomial.var.mul .var).add (NatPolynomial.var.mul .var)

abbrev Bits (n : ℕ) := Fin (width n) → Bool

def pos (b : Bool) (i j : Fin n) : Fin (width n) :=
  finSumFinEquiv (if b then Sum.inr (finProdFinEquiv (i,j))
    else Sum.inl (finProdFinEquiv (i,j)))

def entry (w : Bits n) (b : Bool) (i j : Fin n) := w (pos b i j) = true

theorem ext {w v : Bits n} (h : ∀ b i j, entry w b i j ↔ entry v b i j) : w = v := by
  funext k
  obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := n*n) (n := n*n)).surjective k
  rcases x with x|x
  · obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective x
    exact Bool.eq_iff_iff.mpr (h false i j)
  · obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective x
    exact Bool.eq_iff_iff.mpr (h true i j)

def edge (i j : Fin n) (h : i ≠ j) : Edge n := ⟨{i,j},Finset.card_pair h⟩

theorem edge_cases (e : Edge n) : ∃ i j h, e = edge i j h := by
  obtain ⟨i,j,h,u⟩ := Finset.card_eq_two.mp e.property
  exact ⟨i,j,h,Subtype.ext u⟩

def adj (G : Graph n) (i j : Fin n) := ∃ h : i ≠ j, G (edge i j h) = true

theorem adjacent (G : Graph n) {i j : Fin n} (h : i ≠ j) :
    adj G i j ↔ G (edge i j h) = true :=
  ⟨fun ⟨_,u⟩ => u,fun u => ⟨h,u⟩⟩

theorem flip (G : Graph n) {i j : Fin n} : adj G i j → adj G j i := by
  rintro ⟨h,e⟩
  exact ⟨h.symm,by rw [show edge j i h.symm = edge i j h from
    Subtype.ext (Finset.pair_comm _ _)]; exact e⟩

theorem image_edge (p : PermN n) {i j : Fin n} (h : i ≠ j) :
    move p (edge i j h) = edge (p i) (p j) (p.injective.ne h) := by
  apply Subtype.ext
  simp [move,edge]

theorem stable (p : PermN n) (G : Graph n) :
    G ∈ fixedBy (Graph n) p ↔ ∀ i j, adj G i j ↔ adj G (p i) (p j) := by
  constructor
  · intro u i j
    by_cases h : i = j
    · subst j; simp [adj]
    have e := congrFun (mem_fixedBy.mp u) (move p (edge i j h))
    change G (move p⁻¹ (move p _)) = G _ at e
    rw [move_inv,image_edge] at e
    rw [adjacent _ h,adjacent _ (p.injective.ne h),e]
  · intro u
    apply mem_fixedBy.mpr
    funext e
    obtain ⟨i,j,h,a⟩ := edge_cases (move p⁻¹ e)
    change G (move p⁻¹ e) = G e
    have v := congrArg (move p) a
    rw [move_inv',image_edge] at v
    rw [a,v]
    exact Bool.eq_iff_iff.mpr (((adjacent _ h).symm.trans (u i j)).trans
      (adjacent _ (p.injective.ne h)))

def encode (x : Witness n) : Bits n := fun k =>
  match (finSumFinEquiv (m := n*n) (n := n*n)).symm k with
  | .inl t => let ij := (finProdFinEquiv (m := n) (n := n)).symm t; decide (x.1 ij.1 = ij.2)
  | .inr t => let ij := (finProdFinEquiv (m := n) (n := n)).symm t; decide (adj x.2.val ij.1 ij.2)

@[simp] theorem perm_entry (x : Witness n) (i j : Fin n) :
    entry (encode x) false i j ↔ x.1 i = j := by
  simp only [entry,pos,encode,Bool.false_eq_true,if_false,Equiv.symm_apply_apply,decide_eq_true_eq]

@[simp] theorem graph_entry (x : Witness n) (i j : Fin n) :
    entry (encode x) true i j ↔ adj x.2.val i j := by
  simp only [entry,pos,encode,if_true,Equiv.symm_apply_apply,decide_eq_true_eq]

theorem encode_injective : Function.Injective (encode (n := n)) := by
  rintro ⟨p,G⟩ ⟨q,H⟩ eq
  have u : p = q := by
    apply Equiv.ext
    intro i
    have h := (perm_entry (⟨p,G⟩ : Witness n) i (p i)).mpr rfl
    rw [eq,perm_entry] at h
    exact h.symm
  subst q
  congr 1
  apply Subtype.ext
  funext e
  obtain ⟨i,j,h,rfl⟩ := edge_cases e
  apply Bool.eq_iff_iff.mpr
  rw [← adjacent,← adjacent]
  exact (graph_entry (⟨p,G⟩ : Witness n) i j).symm.trans
    (eq ▸ graph_entry (⟨p,H⟩ : Witness n) i j)

end
end GraphCounts.PairCert
