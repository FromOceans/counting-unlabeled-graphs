import GraphCounts.PrimeWireTree

/-! Add the remaining one-variable factors without any increase
in width. Keep the full centralizer and all within-length terms. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {w : ℕ} {t : SplitTree} {I : List ℕ} {x : ℕ → ℕ}

def scalarLeaf (i k : ℕ) : ℚ :=
  2 ^ energy (List.replicate k i) / (z (List.replicate k i) : ℚ)

def prepend (v : 0 < w) (T : Contraction w) : List ℕ → Contraction w
  | [] => T
  | i::J => .join (.input i (fun k => signal ⟨0,v⟩ (scalarLeaf i k)))
      (prepend v T J) (route fun _ j => signal j 1)

theorem prepend_leaves (v : 0 < w) (T : Contraction w) (I : List ℕ) :
    leaves (prepend v T I) = I ++ leaves T := by
  induction I with
  | nil => rfl
  | cons i J ih => rw [prepend,leaves,ih,leaves]; rfl

theorem attach_support (x : ℕ → ℕ) (t : SplitTree) (I : List ℕ) :
    ∀ i ∈ attach x (expandAt x t) I, i ∈ I ++ labels t := by
  induction I with
  | nil => exact expand_support _ _
  | cons j J ih =>
    intro i w
    rw [List.cons_append,List.mem_cons]
    exact (List.mem_append.mp w).imp (fun b => (List.mem_replicate.mp b).2) (ih i)

def fullAmplitude (x : ℕ → ℕ) (t : SplitTree) (E : ℕ) (I : List ℕ) : ℚ :=
  2 ^ (separateEnergy x I + E) / (z (attach x (expandAt x t) I) : ℚ)

theorem prepend_contract (v : 0 < w) (T : Contraction w) (E : ℕ) {j : Fin w}
    (a : contract T x = signal j (2^E / (z (expandAt x t) : ℚ)))
    (nd : (I ++ labels t).Nodup) :
    contract (prepend v T I) x = signal j (fullAmplitude x t E I) := by
  induction I with
  | nil => simpa [prepend,fullAmplitude,separateEnergy,attach] using a
  | cons i J ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    have dis : ∀ k ∈ List.replicate (x i) i, k ∉ attach x (expandAt x t) J := by
      intro k b c
      have e := (List.mem_replicate.mp b).2
      exact nd.1 (e ▸ attach_support x t J k c)
    rw [prepend,contract,contract,ih nd.2,route_signal,scale_signal,mul_one]
    have e : separateEnergy x (i::J) = energy (List.replicate (x i) i) + separateEnergy x J := rfl
    simp only [scalarLeaf,fullAmplitude,attach,z_append dis,Nat.cast_mul,e,add_assoc]
    rw [div_mul_div_comm,← pow_add]

theorem prepend_read (v : 0 < w) (T : Contraction w) (n u : ℕ) {j : Fin w}
    (a : contract T x = signal j (amplitude (2*u) (massUnit n (2*u)) (32*levels t*u) x t))
    (nd : (I ++ labels t).Nodup) :
    readWire w n.factorial (contract (prepend v T I) x) = estimatedTerm n u x t I := by
  rw [prepend_contract v T (estimateAt n u x t) a nd,read_signal]
  simp only [estimatedTerm,estimateTotal,fullAmplitude,mul_div_assoc]

end
end GraphCounts.BitLayer.OnePass.Cut
