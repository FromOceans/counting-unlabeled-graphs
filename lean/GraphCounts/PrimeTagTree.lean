import GraphCounts.PrimeTagGate
import GraphCounts.PrimeWireSharp

/-! Impose the full support condition on any read-once tree at
a multiplicative cost of n+1, independent of its shape. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {w n e : ℕ} {t : Contraction w} {out : Wire w →ₗ[ℚ] ℚ}

def tagged (n : ℕ) : Contraction w → Contraction ((n+1)*w)
  | .input i f => .input i fun k => placeTag n w (k*i) (f k)
  | .join L R F => .join (tagged n L) (tagged n R) (taggedGate n F)

def taggedOut (n : ℕ) (out : Wire w →ₗ[ℚ] ℚ) :=
  out.comp (readTag w (Fin.last n))

theorem tag_leaves (n : ℕ) (t : Contraction w) : leaves (tagged n t) = leaves t := by
  induction t with
  | input => rfl
  | join L R F a b => rw [tagged,leaves,leaves,a,b]

theorem tag_contract (n : ℕ) (x : ℕ → ℕ) (t : Contraction w) :
    contract (tagged n t) x =
      placeTag n w (((leaves t).map fun i => x i*i).sum) (contract t x) := by
  induction t with
  | input => simp [contract,tagged,leaves]
  | join L R F a b =>
    rw [tagged,contract,a,b,tagged_gate,leaves,List.map_append,List.sum_append,contract]

theorem tag_sum {I L : List ℕ} (nd : I.Nodup) (h : Supported I L) :
    (I.map fun i => L.count i*i).sum = L.sum := by
  let X := I.flatMap fun i => List.replicate (L.count i) i
  have c (j : ℕ) (J : List ℕ) :
      (J.flatMap fun i => List.replicate (L.count i) i).count j = J.count j * L.count j := by
    induction J with
    | nil => simp
    | cons i J ih =>
      rw [List.flatMap_cons,List.count_append,List.count_replicate,ih,List.count_cons]
      by_cases y : i = j <;> simp [y,add_mul,add_comm]
  have p : X.Perm L := by
    apply List.perm_iff_count.mpr
    intro j
    unfold X
    rw [c]
    by_cases y : j ∈ L
    · rw [List.count_eq_one_of_mem nd (h j y).2,one_mul]
    · rw [List.count_eq_zero_of_not_mem y,mul_zero]
  rw [← p.sum_eq]
  unfold X
  clear p c h nd
  induction I with
  | nil => rfl
  | cons i I ih => rw [List.flatMap_cons,List.sum_append,List.sum_replicate_nat,List.map_cons,
      List.sum_cons,ih]

theorem impose_mask (nd : (leaves t).Nodup) (a : ApproxPartitions e n t out) :
    Masked e n (tagged n t) (taggedOut n out) := by
  intro L h
  rw [tag_leaves] at h
  rw [taggedOut,LinearMap.comp_apply,tag_contract,tag_sum nd h,tag_at,Fin.val_last]
  by_cases y : L.sum = n
  · rw [if_pos y.symm]; exact a L h y
  · simp [if_neg (Ne.symm y),tensor,y,Near]

def RealizesMask (n u w : ℕ) := ∃ T : Contraction w, ∃ out : Wire w →ₗ[ℚ] ℚ,
    (leaves T).Nodup ∧ (∀ i, i ∈ leaves T ↔ 0 < i ∧ i ≤ n) ∧
    Masked (n^2/u) n T out

theorem tag_realizes {u : ℕ} (a : Realizes n u w) : RealizesMask n u ((n+1)*w) := by
  obtain ⟨T,f,d,l,r⟩ := a
  exact ⟨tagged n T,taggedOut n f,by rwa [tag_leaves],by rw [tag_leaves]; exact l,impose_mask d r⟩

end
end GraphCounts.BitLayer.OnePass.Cut
