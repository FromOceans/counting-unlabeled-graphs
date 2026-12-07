import GraphCounts.JointHistogram

/-! The mixed gcd matrix of a concatenation of scaled cycle lists. -/
namespace GraphCounts.Decode

structure GroupData where
  scale : ℕ
  lengths : List ℕ

def GroupData.cycles (g : GroupData) := dilate g.scale g.lengths

/-- After removing the common scale, the two remaining factors must
be coprime to the opposite cycle lengths. -/
def Compatible (g h : GroupData) : Prop :=
  ∃ a b : ℕ, let r := Nat.gcd g.scale h.scale
             g.scale = r*a ∧ h.scale = r*b ∧ a.Coprime b ∧
             (∀ y ∈ h.lengths, a.Coprime y) ∧ (∀ x ∈ g.lengths, b.Coprime x)

theorem cross_gcd {r a b x y : ℕ} (hab : a.Coprime b)
    (hy : a.Coprime y) (hx : b.Coprime x) :
    Nat.gcd (r*a*x) (r*b*y) = r*Nat.gcd x y := by
  rw [mul_assoc r a,mul_assoc r b,Nat.gcd_mul_left,
    (hab.mul_right hy).gcd_mul_left_cancel,Nat.gcd_comm x (b*y),
    hx.gcd_mul_left_cancel,Nat.gcd_comm y x]

theorem cross_G {g h : GroupData} (ok : Compatible g h) :
    G g.cycles h.cycles = Nat.gcd g.scale h.scale * G g.lengths h.lengths := by
  obtain ⟨a,b,ha,hb,hab,hy,hx⟩ := ok
  let r := Nat.gcd g.scale h.scale
  have row (x) (hxx : x ∈ g.lengths) :
      F (g.scale*x) h.cycles = r * F x h.lengths := by
    have aux (L : List ℕ) (hl : ∀ y ∈ L, a.Coprime y) :
        F (g.scale*x) (dilate h.scale L) = r * F x L := by
      induction L with
      | nil => simp [F,dilate]
      | cons y L ih =>
        obtain ⟨hy',ht⟩ := List.forall_mem_cons.mp hl
        change Nat.gcd (g.scale*x) (h.scale*y) + F (g.scale*x) (dilate h.scale L) =
          r*(Nat.gcd x y + F x L)
        have he : Nat.gcd (g.scale*x) (h.scale*y) = r*Nat.gcd x y := by
          exact (congrArg₂ Nat.gcd (congrArg (· * x) ha) (congrArg (· * y) hb)).trans
            (cross_gcd hab hy' (hx x hxx))
        rw [he,ih ht,mul_add]
    exact aux _ hy
  have aux (L : List ℕ) (hl : ∀ x ∈ L, x ∈ g.lengths) :
      G (dilate g.scale L) h.cycles = r * G L h.lengths := by
    induction L with
    | nil => simp [G,dilate]
    | cons x L ih =>
      obtain ⟨hxx,ht⟩ := List.forall_mem_cons.mp hl
      change F (g.scale*x) h.cycles + G (dilate g.scale L) h.cycles =
        r*(F x h.lengths + G L h.lengths)
      rw [row x hxx,ih ht,mul_add]
  exact aux _ (fun _ h => h)

def merged (gs : List GroupData) := gs.flatMap GroupData.cycles

def entry (g h : GroupData) := Nat.gcd g.scale h.scale * G g.lengths h.lengths

theorem G_append (A B C : List ℕ) : G (A++B) C = G A C + G B C := by
  simp [G]

theorem G_symm (A B : List ℕ) : G A B = G B A := by
  induction A with
  | nil => simp [G,F]
  | cons x A ih =>
    change F x B + G A B = _
    rw [G_cons,ih]

theorem mixed_row (g : GroupData) (gs : List GroupData)
    (ok : ∀ h ∈ gs, Compatible g h) :
    G g.cycles (merged gs) = (gs.map (entry g)).sum := by
  induction gs with
  | nil => rw [G_symm]; simp [merged,G]
  | cons h gs ih =>
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp ok
    change G g.cycles (h.cycles ++ merged gs) = entry g h + (gs.map (entry g)).sum
    rw [G_symm,G_append,G_symm h.cycles,G_symm (merged gs),cross_G hh,ih ht]
    rfl

def matrixCode : List GroupData → ℕ
  | [] => 0
  | g::gs => g.scale * G g.lengths g.lengths + 2*(gs.map (entry g)).sum + matrixCode gs

theorem mixed_energy (gs : List GroupData) (ok : gs.Pairwise Compatible) :
    2*energy (merged gs) + oddCount (merged gs) = matrixCode gs := by
  rw [energy_eq]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hg,ht⟩ := List.pairwise_cons.mp ok
    change G (g.cycles ++ merged gs) (g.cycles ++ merged gs) = _
    have ha : G g.cycles g.cycles = g.scale * G g.lengths g.lengths := G_dilate _ _ _
    rw [G_append,G_symm g.cycles,G_append,G_symm (merged gs) (_ ++ _),G_append,
      G_symm (merged gs) g.cycles,ha,mixed_row g gs hg,ih ht,matrixCode]
    omega

end GraphCounts.Decode

namespace GraphCounts.Decode

/-- Each pair is a weight and a digit, in decreasing weight order. -/
def weighted : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (w,x)::xs => w*x + weighted xs

def separated (B : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (w,x)::xs => 0 < w ∧ x ≤ B ∧ (∀ p ∈ xs, (B+1)*p.1 ≤ w) ∧ separated B xs

def readWeights : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w::ws, v => v/w :: readWeights ws (v%w)

theorem tail_lt (B w : ℕ) (xs : List (ℕ × ℕ)) (hw : 0 < w)
    (hs : separated B xs) (h : ∀ p ∈ xs, (B+1)*p.1 ≤ w) : weighted xs < w := by
  induction xs generalizing w with
  | nil => exact hw
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    obtain ⟨hv,hx,ht,hu⟩ := hs
    have ha : (B+1)*v ≤ w := h (v,x) (by simp)
    rw [weighted]
    nlinarith only [ha,ih v hv hu ht,Nat.mul_le_mul_left v hx]

theorem greedy_correct {B : ℕ} (xs : List (ℕ × ℕ)) (hs : separated B xs) :
    readWeights (xs.map Prod.fst) (weighted xs) = xs.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨w,x⟩ := p
    obtain ⟨hw,_,ht,hu⟩ := hs
    have h := tail_lt B w xs hw hu ht
    change readWeights (w :: xs.map Prod.fst) (w*x + weighted xs) = x :: xs.map Prod.snd
    rw [readWeights,Nat.mul_add_div hw,Nat.div_eq_of_lt h,add_zero,Nat.mul_add_mod,
      Nat.mod_eq_of_lt h,ih hu]

end GraphCounts.Decode
