import GraphCounts.Prefix

/-! The semantic counting steps at the verifier end of the hardness reduction.
    A configuration is a whole tape row. The transition function is deterministic.
    No claim about compilation to a fixed first-order vocabulary is made here. -/
namespace GraphCounts.Tableau
noncomputable section
open Equiv
variable {W S : Type}

/-- Values at times 0 through t, with a constraint at each successive pair. -/
def run (next : S → S) (s : S) : ℕ → S
  | 0 => s
  | i+1 => next (run next s i)

def accepts (init : W → S) (next : S → S) (ok : S → Prop) (t : ℕ) :=
  {w : W // ok (run next (init w) t)}

def legal (init : W → S) (next : S → S) (ok : S → Prop) (t : ℕ)
    (w : W) (row : Fin (t+1) → S) : Prop :=
  row 0 = init w ∧ (∀ i : Fin t, row i.succ = next (row i.castSucc)) ∧
    ok (row (Fin.last t))

def models (init : W → S) (next : S → S) (ok : S → Prop) (t : ℕ) :=
  {z : W × (Fin (t+1) → S) // legal init next ok t z.1 z.2}

variable (init : W → S) (next : S → S) (ok : S → Prop) (t : ℕ)

theorem forced (w : W) (row : Fin (t+1) → S) (h : legal init next ok t w row)
    (i : Fin (t+1)) : row i = run next (init w) i.val := by
  induction i using Fin.induction with
  | zero => exact h.1
  | succ i ih =>
    rw [h.2.1 i, ih]
    rfl

/-- A satisfying tableau has no multiplicity from intermediate rows. -/
def tableauEquiv : models init next ok t ≃ accepts init next ok t where
  toFun z := ⟨z.val.1, by
    have ha := z.property.2.2
    rw [forced init next ok t _ _ z.property (Fin.last t)] at ha
    exact ha⟩
  invFun w := ⟨(w.val, fun i => run next (init w.val) i.val), rfl, fun _ => rfl, w.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact (forced init next ok t _ _ z.property i).symm
  right_inv _ := rfl

/-- The role links are a coherent family of bijections between copies
    of Fin m.  Coordinate 0 is the distinguished copy. -/
def Links (m k : ℕ) :=
  {L : Fin (k+1) → Fin (k+1) → PermN m //
    ∀ i j l, L j l * L i j = L i l}

variable {m k : ℕ}

def baseMap (f : Fin k → PermN m) : Fin (k+1) → PermN m :=
  Fin.cases 1 f

def linksEquiv (m k : ℕ) : Links m k ≃ (Fin k → PermN m) where
  toFun L i := L.val 0 i.succ
  invFun f := ⟨fun i j => baseMap f j * (baseMap f i)⁻¹, by
    intro i j l
    simp [mul_assoc]⟩
  left_inv L := by
    have hz : L.val 0 0 = 1 := by
      apply mul_left_cancel (a := L.val 0 0)
      rw [L.property 0 0 0, mul_one]
    have hb (i : Fin (k+1)) : baseMap (fun j => L.val 0 j.succ) i = L.val 0 i := by
      cases i using Fin.cases with
      | zero => exact hz.symm
      | succ j => rfl
    apply Subtype.ext
    funext i j
    change baseMap _ j * (baseMap _ i)⁻¹ = L.val i j
    rw [hb, hb, ← L.property 0 i j, mul_assoc, mul_inv_cancel, mul_one]
  right_inv f := by
    funext i
    change f i * (1 : PermN m)⁻¹ = f i
    simp

theorem links_card (m k : ℕ) : Nat.card (Links m k) = m.factorial ^ k := by
  rw [Nat.card_congr (linksEquiv m k), Nat.card_fun,
    Nat.card_eq_fintype_card (α := PermN m), Fintype.card_perm, Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]

/-- Models with an explicit enumeration of the ordered domain and all role links. -/
def Encoded (m k : ℕ) := (PermN m × Links m k) × models init next ok t

theorem exact_multiplicity (m k : ℕ) :
    Nat.card (Encoded init next ok t m k) =
      (m.factorial * m.factorial ^ k) * Nat.card (accepts init next ok t) := by
  unfold Encoded
  rw [Nat.card_prod, Nat.card_prod, links_card, Nat.card_congr (tableauEquiv init next ok t),
    Nat.card_eq_fintype_card (α := PermN m), Fintype.card_perm, Fintype.card_fin]

theorem decode_accepting_count (m k : ℕ) :
    Nat.card (Encoded init next ok t m k) / (m.factorial * m.factorial ^ k) =
      Nat.card (accepts init next ok t) := by
  rw [exact_multiplicity, Nat.mul_div_cancel_left _ (Nat.mul_pos
    (Nat.factorial_pos m) (Nat.pow_pos (Nat.factorial_pos m)))]

/-- The truth-vector extension in Lemma 7: one allowed cell per row, forced
    by agreement with every atom. A forbidden vector admits no extension. -/
def Extension {X I : Type} (atom : X → I → Bool) (allowed : (I → Bool) → Prop) :=
  {cell : X → {v : I → Bool // allowed v} // ∀ x i, (cell x).val i = atom x i}

theorem truth_extension {X I : Type} (atom : X → I → Bool)
    (allowed : (I → Bool) → Prop) :
    Nonempty (Extension atom allowed) ↔ ∀ x, allowed (atom x) := by
  constructor
  · rintro ⟨c⟩ x
    rw [← funext (c.property x)]
    exact (c.val x).property
  · intro h
    exact ⟨⟨fun x => ⟨atom x, h x⟩, fun _ _ => rfl⟩⟩

theorem truth_unique {X I : Type} (atom : X → I → Bool)
    (allowed : (I → Bool) → Prop) (u v : Extension atom allowed) : u = v := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext i
  exact (u.property x i).trans (v.property x i).symm

end
end GraphCounts.Tableau
