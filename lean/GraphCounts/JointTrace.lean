import GraphCounts.TupleWork

/-! Propagate correctness and a single size bound along every branch of
the recursive joint solver, including shifted mark targets. -/
namespace GraphCounts.Mark.Joint
open Finset
structure Call where
  marks : List ℕ
  n : ℕ
  c : ℕ
  m : ℕ → ℕ
  f : ℕ → ℕ

namespace Call
variable {oracle : ℕ → ℕ} {r R : ℕ} {u v : Call}

structure Valid (oracle : ℕ → ℕ) (a₀ : Call) : Prop where
  cycles : a₀.c ≤ a₀.n
  nodup : a₀.marks.Nodup
  valid : ∀ e ∈ a₀.marks, 0 < e ∧ a₀.m e ≤ a₀.c ∧ a₀.f e ≤ e*a₀.c
  correct : ∀ i ∈ queries a₀.marks a₀.n a₀.c, oracle i = a i

def Small (r : ℕ) (a₀ : Call) :=
  a₀.n ≤ r ∧ a₀.c ≤ r ∧ ∀ e ∈ a₀.marks, e ≤ r

def value (oracle : ℕ → ℕ) (a₀ : Call) :=
  solve oracle a₀.marks a₀.n a₀.c a₀.m a₀.f

def child (d : ℕ) (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ)
    (i : Fin ((Plan.make n c d).B+1)) : Call :=
  let p := Plan.make n c d
  ⟨L,p.N i,p.C i,m,shift d c (p.C i) f⟩

inductive Reach (root : Call) : Call → Prop
  | self : Reach root root
  | step {d L n c m f} (e : Reach root ⟨d::L,n,c,m,f⟩)
      (i : Fin ((Plan.make n c d).B+1)) : Reach root (child d L n c m f i)

variable {d n c : ℕ} {L : List ℕ} {m f : ℕ → ℕ}

theorem Valid.child_valid (h : Valid oracle ⟨d::L,n,c,m,f⟩)
    (i : Fin ((Plan.make n c d).B+1)) : Valid oracle (child d L n c m f i) := by
  obtain ⟨⟨hd,_,_⟩,hs⟩ := List.forall_mem_cons.mp h.valid
  let p := Plan.make n c d
  have g : p.Good := Plan.good_make hd h.cycles
  have le : c ≤ p.C i := g.cB.trans (g.BC i)
  refine ⟨g.feasible i,(List.nodup_cons.mp h.nodup).2,?_,?_⟩
  · intro e he
    obtain ⟨hp,hm,hf⟩ := hs e he
    refine ⟨hp,hm.trans le,?_⟩
    change f e + (p.C i-c)*Nat.gcd e d ≤ e*p.C i
    have a := Nat.mul_le_mul_left (p.C i-c) (Nat.gcd_le_left d hp)
    rw [mul_comm (p.C i-c) e,Nat.mul_sub_left_distrib] at a
    have := Nat.mul_le_mul_left e le
    change f e ≤ e*c at hf
    omega
  · intro j hj
    apply h.correct
    change j ∈ queries (d::L) n c
    rw [queries]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hj⟩

theorem Reach.valid (e : Reach u v) (h : Valid oracle u) : Valid oracle v := by
  induction e with
  | self => exact h
  | step _ i ih => exact ih.child_valid i

theorem Valid.output (h : Valid oracle u) :
    value oracle u ≤ 2^(2*(u.n*u.n)) := by
  rw [value,solve_correct _ _ h.cycles h.nodup h.valid _ h.correct]
  exact joint_bound _ _ _ _ _

theorem radius (l r : ℕ) : r ≤ bound l r := by
  induction l generalizing r with
  | zero => rw [bound]; omega
  | succ l ih =>
    rw [bound]
    exact le_trans (show r ≤ nextSize r from Nat.le_add_right _ _) (ih _)

theorem Reach.radius_eq (e : Reach u v) (h : Small r u) :
    ∃ s, Small s v ∧ bound v.marks.length s = bound u.marks.length r := by
  induction e with
  | self => exact ⟨r,h,rfl⟩
  | @step d L n c m f _ i ih =>
    obtain ⟨s,⟨hn,hc,hl⟩,eq⟩ := ih
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
    obtain ⟨a,b,le⟩ := next_le hn hc hd i
    exact ⟨nextSize s,⟨a,b,fun x hx => (ht x hx).trans le⟩,eq⟩

theorem Fits_mono {p : Plan} (hp : Fits p r) (h : r ≤ R) : Fits p R :=
  ⟨hp.n.trans h,hp.c.trans h,hp.d.trans h,hp.B.trans h,hp.H.trans h,hp.S.trans h,
    hp.x.trans h,fun i hi => (hp.N i hi).trans h,fun i hi => (hp.C i hi).trans h⟩

theorem Reach.fits (e : Reach u ⟨d::L,n,c,m,f⟩) (h : Small r u) :
    Fits (Plan.make n c d) (bound u.marks.length r) := by
  obtain ⟨s,⟨hn,hc,hl⟩,eq⟩ := e.radius_eq h
  rw [← eq]
  exact Fits_mono (fits_make hn hc (hl d (by simp))) (radius L.length (nextSize s))

theorem Reach.scaled (e : Reach u ⟨d::L,n,c,m,f⟩) (h : Small r u) (ok : Valid oracle u)
    (i : Fin ((Plan.make n c d).B+1)) :
    let p := Plan.make n c d
    (scale (p.C i) p.d p.S p.B p.H * value oracle (child d L n c m f i)).size ≤
      Fits.bits (bound u.marks.length r) := by
  intro p
  have hi := Nat.le_of_lt_succ i.isLt
  have fit := e.fits h
  apply fit.scaled_bound hi
  have a := ((e.valid ok).child_valid i).output
  have b := (fit.N i hi).trans Fits.le_cap
  exact a.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul b b)))

theorem Reach.leaf_query (e : Reach u ⟨[],n,c,m,f⟩) (h : Small r u)
    (i : Fin (2*(n-c)+1)) : query (n-c) i ≤ bound u.marks.length r := by
  obtain ⟨s,⟨hn,_,_⟩,eq⟩ := e.radius_eq h
  rw [← eq]
  exact (query_bound n c i).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2))
    (Nat.mul_le_mul_left _ hn))

theorem branch_bits_poly (k : ℕ) : NatPolynomial (fun r => Fits.bits (bound k r)) :=
  Fits.bits_poly.comp (bound_poly k)

end Call
end GraphCounts.Mark.Joint
