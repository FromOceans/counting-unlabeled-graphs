import GraphCounts.DirectTree

/-! Every lookup follows at most one path through the source maps.
Composition concatenates paths without duplicating them. -/
namespace GraphCounts.Flat
open Register
variable {ι κ : Type} {v : ι → Link} {r R : ℕ}

def Depth (v : ι → Link) (r : ℕ) := ∀ i, (v i).depth ≤ r

theorem Depth.follow_le (h : Depth v r) (a : Src ι) : (follow v a).depth ≤ r+1 := by
  cases a with
  | lit => exact Nat.succ_le_succ (Nat.zero_le _)
  | slot i => exact Nat.succ_le_succ (h i)

theorem depth (t : Tree ι κ) (s : State) (h : Depth v r) :
    Depth (direct t s v).env (r+t.nodes) := by
  induction t generalizing s r with
  | ret w => exact fun i => h.follow_le (w i)
  | rename w p ih =>
    have a := ih s (r := r+1) (v := fun i => follow v (w i)) (fun i => h.follow_le _)
    intro i
    simp only [direct,Tree.nodes]
    exact (a i).trans (by omega)
  | keep p ih =>
    intro i
    cases i with
    | inl i =>
      simp only [direct,join,Sum.elim_inl,tick,Tree.nodes]
      have := h i
      omega
    | inr i =>
      simp only [direct,join,Sum.elim_inr,tick,Tree.nodes]
      have := ih s h i
      omega
  | seq p q a b =>
    intro i
    simp only [direct,Tree.nodes]
    exact (b _ (a s h) i).trans (by omega)
  | pair p q a b =>
    intro i
    cases i with
    | inl i =>
      simp only [direct,join,Sum.elim_inl,tick,Tree.nodes]
      have := a s h i
      omega
    | inr i =>
      simp only [direct,join,Sum.elim_inr,tick,Tree.nodes]
      have := b (direct p s v).state h i
      omega
  | bin op p q a b =>
    intro i
    simp only [direct,Tree.nodes]
    omega

theorem visits (t : Tree ι κ) (s : State) (h : Depth v r) (hr : r+t.nodes ≤ R) :
    (direct t s v).visits ≤ t.nodes + t.code.gates*(2*R) := by
  induction t generalizing s r with
  | ret => simp [direct,Tree.nodes,Tree.code,Code.gates]
  | rename w p ih =>
    rw [Tree.nodes] at hr
    have a := ih s (v := fun i => follow v (w i)) (r := r+1)
      (fun _ => h.follow_le _) (by omega)
    simp only [direct,Tree.nodes,Tree.code,Code.rewire_gates]
    omega
  | keep p ih =>
    rw [Tree.nodes] at hr
    have a := ih s h (by omega)
    simp only [direct,Tree.nodes,Tree.code,Code.keep_gates]
    omega
  | seq p q a b =>
    rw [Tree.nodes] at hr
    have x := a s h (by omega)
    have y := b (direct p s v).state (depth p s h) (by omega)
    simp only [direct,Tree.nodes,Tree.code,Code.seq_gates,add_mul]
    omega
  | pair p q a b =>
    rw [Tree.nodes] at hr
    have x := a s h (by omega)
    have y := b (direct p s v).state h (by omega)
    simp only [direct,Tree.nodes,Tree.code,Code.pair_gates,add_mul]
    omega
  | bin op p q a b =>
    rw [Tree.nodes] at hr
    have x := a s h (by omega)
    have y := b (direct p s v).state h (by omega)
    have u := depth p s h ()
    have w := depth q (direct p s v).state h ()
    simp only [direct,Tree.nodes,Tree.code,Code.binary_gates,add_mul,one_mul]
    omega

end GraphCounts.Flat
