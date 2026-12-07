import GraphCounts.Shift

/-! Iterated marked-cycle refinement. The query set does not depend on the
requested table cell, on any previous answer, or on the oracle itself. -/
namespace GraphCounts.Mark.Joint
open Finset Decode

def queries : List ℕ → ℕ → ℕ → Finset ℕ
  | [], n, c => univ.image (query (n-c))
  | d::L, n, c =>
    let p := Plan.make n c d
    univ.biUnion fun j : Fin (p.B+1) => queries L (p.N j) (p.C j)

def solve (oracle : ℕ → ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ
  | [], n, c, _, _ => recoverWeight n (n-c) fun k => oracle (query (n-c) k)
  | d::L, n, c, m, f =>
    let p := Plan.make n c d
    let vals := fun j : Fin (p.B+1) => solve oracle L (p.N j) (p.C j) m (shift d c (p.C j) f)
    refineStep p vals (c-m d) (d*c-f d)

theorem solve_correct {L : List ℕ} {n c : ℕ} (m f : ℕ → ℕ)
    (hc : c ≤ n) (hn : L.Nodup) (valid : ∀ e ∈ L, 0 < e ∧ m e ≤ c ∧ f e ≤ e*c)
    (oracle : ℕ → ℕ) (answers : ∀ i ∈ queries L n c, oracle i = a i) :
    solve oracle L n c m f = joint n c L m f := by
  induction L generalizing n c f with
  | nil =>
    rw [solve,recoverA_correct n c hc _ (fun k => answers _
      (by rw [queries]; exact mem_image.mpr ⟨k,mem_univ _,rfl⟩))]
    simp [joint,refined,test,A]
  | cons d L ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨⟨hp,hm,hf⟩,hs⟩ := List.forall_mem_cons.mp valid
    let p := Plan.make n c d
    have g : p.Good := Plan.good_make hp hc
    rw [solve]
    apply joint_step m f hp hc hd hm hf
    intro j
    have hle : c ≤ p.C j := g.cB.trans (g.BC j)
    apply ih _ (g.feasible j) ht
    · intro e he
      obtain ⟨he,hm,hf⟩ := hs e he
      refine ⟨he,hm.trans hle,?_⟩
      have hh := Nat.mul_le_mul_left (p.C j-c) (Nat.gcd_le_left d he)
      change f e + (p.C j-c)*Nat.gcd e d ≤ e*p.C j
      rw [mul_comm (p.C j-c) e,Nat.mul_sub_left_distrib] at hh
      have := Nat.mul_le_mul_left e hle
      omega
    · intro i hi
      apply answers
      rw [queries]
      exact mem_biUnion.mpr ⟨j,mem_univ _,hi⟩

/-- A decoder with no access to the oracle outside the prescribed finite set. -/
def decode (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) (v : ↥(queries L n c) → ℕ) :=
  solve (fun i => if h : i ∈ queries L n c then v ⟨i,h⟩ else 0) L n c m f

theorem joint_marks {L : List ℕ} {n c : ℕ} (m f : ℕ → ℕ)
    (hc : c ≤ n) (hn : L.Nodup) (valid : ∀ e ∈ L, 0 < e ∧ m e ≤ c ∧ f e ≤ e*c)
    (v : ↥(queries L n c) → ℕ) (hv : ∀ i, v i = a i.val) :
    decode L n c m f v =
      ∑ p ∈ (univ : Finset (PermN n)).filter (fun p => cycles p = c ∧
        test L m f (shape p).parts), 2^E p := by
  apply solve_correct m f hc hn valid
  intro i hi
  simp [hi,hv]

end GraphCounts.Mark.Joint
