import GraphCounts.SparseGraph

/-! Carry a single vector of representatives across changes of support.
A closed column is restored exactly before the next band starts. -/
namespace GraphCounts.BitLayer.Sparse

structure Frame where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  base : ℕ → ℕ
  low : ℕ → ℕ

namespace Frame
variable (F : Frame) {D u v k : ℕ} {c x : ℕ → ℕ}

def Sound (D : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ k ≤ D, F.low k % 2^F.lo k = c k % 2^F.lo k ∧
    ∃ R < 2^F.hi k, c k = F.base k + R

def finishAt (u k a : ℕ) :=
  if F.hi k ≤ max u (F.lo k) then F.base k + minus (2^F.hi k) a (F.base k) else a

def Knows (u k a y : ℕ) : Prop :=
  a ≡ y [MOD 2^max u (F.lo k)] ∧ (F.hi k ≤ max u (F.lo k) → a = y)

def Tracks (D u : ℕ) (x c : ℕ → ℕ) : Prop := ∀ k ≤ D, F.Knows u k (x k) (c k)

variable {F}

theorem finish_ok (s : F.Sound D c) (hk : k ≤ D) {a : ℕ}
    (h : a ≡ c k [MOD 2^max u (F.lo k)]) :
    F.Knows u k (F.finishAt u k a) (c k) := by
  rw [finishAt]
  split
  · next e =>
    obtain ⟨R,r,g⟩ := (s k hk).2
    have d := h.of_dvd (Nat.pow_dvd_pow 2 e)
    rw [g] at d ⊢
    rw [minus_ok (Nat.two_pow_pos _) d,Nat.mod_eq_of_lt r]
    exact ⟨Nat.ModEq.refl _,fun _ => rfl⟩
  · next e => exact ⟨h,fun a => (e a).elim⟩

def initialRow (F : Frame) (k : ℕ) := F.finishAt 0 k (F.low k)

theorem initial_ok (s : F.Sound D c) : F.Tracks D 0 F.initialRow c := by
  intro i hi
  apply finish_ok s hi
  rw [max_eq_right (Nat.zero_le _)]
  exact (s i hi).1

def Clean (F : Frame) (D u v : ℕ) : Prop :=
  u ≤ v ∧ ∀ k ≤ D, (F.lo k ≤ u ∨ v ≤ F.lo k) ∧ (F.hi k ≤ u ∨ v ≤ F.hi k)

def active (F : Frame) (D u v : ℕ) : Finset (Fin (D+1)) :=
  Finset.univ.filter fun i => F.lo i.val ≤ u ∧ v ≤ F.hi i.val

theorem inactive_ok (z : F.Clean D u v) (h : F.Tracks D u x c)
    {i : Fin (D+1)} (e : i ∉ F.active D u v) : F.Knows v i.val (x i.val) (c i.val) := by
  have hk := Nat.le_of_lt_succ i.isLt
  have a := h i.val hk
  have t := z.2 i.val hk
  have l := z.1
  simp [active] at e
  by_cases y : v ≤ F.lo i.val
  · rw [Knows,max_eq_right y]
    rwa [Knows,max_eq_right (l.trans y)] at a
  have b := a.2 (by omega)
  rw [b]
  exact ⟨Nat.ModEq.refl _,fun _ => rfl⟩

theorem ready (z : F.Clean D u (u+v)) (h : F.Tracks D u x c)
    (i : Fin (D+1)) :
    x i.val % 2^(u+mask v (F.active D u (u+v)) i) =
    c i.val % 2^(u+mask v (F.active D u (u+v)) i) := by
  rw [mask]
  split
  · exact (h _ (Nat.le_of_lt_succ i.isLt)).1.of_dvd
      (Nat.pow_dvd_pow 2 (by omega))
  · next e => exact (inactive_ok z h e).1.of_dvd (Nat.pow_dvd_pow 2 (by omega))

end Frame
end GraphCounts.BitLayer.Sparse
