import GraphCounts.PrimeSplitHeight

/-! A single hierarchy for all partitions of n. The scalar lengths
come first in the leaf order and need no ancestor coordinates. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {S n u : ℕ} {I L : List ℕ} {t : SplitTree}

def heightCap (S : ℕ) := S.size * (S.size+1)

structure Plan (n S : ℕ) (t : SplitTree) (I : List ℕ) : Prop where
  adm : Admissible S t
  depth : levels t ≤ heightCap S
  short : (labels t).length ≤ S
  large : ∀ i ∈ I, S < i
  unique : (I ++ labels t).Nodup
  cover : ∀ i, i ∈ I ++ labels t ↔ 0 < i ∧ i ≤ n

theorem plan_exists (a : 0 < n) (b : 0 < S) : ∃ t I, Plan n S t I := by
  let T := Icc 1 (min n S)
  have e : T.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,le_min a b⟩⟩
  have h (i) (w : i ∈ T) : Under S 1 S.size i := by
    obtain ⟨c,d⟩ := mem_Icc.mp w
    have f := d.trans (min_le_right _ _)
    exact ⟨f,one_dvd _,by simpa using c,by simpa using f.trans_lt (Nat.lt_size_self S)⟩
  obtain ⟨r,y,z,m,k⟩ := build_under (by decide) e h
  refine ⟨r,(Ioc S n).toList,y,k,?_,?_,?_,?_⟩
  · have f : (labels r).toFinset = T := by ext; simp [m]
    rw [← List.toFinset_card_of_nodup z,f]
    simp [T,Nat.card_Icc]
  · exact fun i w => (mem_Ioc.mp (mem_toList.mp w)).1
  · refine List.nodup_append.mpr ⟨nodup_toList _,z,?_⟩
    intro i hi _ w rfl
    exact not_lt_of_ge ((mem_Icc.mp ((m _).mp w)).2.trans (min_le_right _ _))
      (mem_Ioc.mp (mem_toList.mp hi)).1
  · intro i
    simp only [List.mem_append,mem_toList,mem_Ioc,m,T,mem_Icc]
    omega

theorem expand_count (x : ℕ → ℕ) (t : SplitTree) (i : ℕ) :
    (expandAt x t).count i = (labels t).count i * x i := by
  induction t with
  | tip j =>
    by_cases h : j = i <;> simp [expandAt,labels,List.count_replicate,h]
  | fork g p l r a b => simp only [expandAt,labels,List.count_append,a,b,add_mul]

theorem attach_count (x : ℕ → ℕ) (t : SplitTree) (I : List ℕ) (i : ℕ) :
    (attach x (expandAt x t) I).count i = (I ++ labels t).count i * x i := by
  induction I with
  | nil => simpa [attach] using expand_count x t i
  | cons j J ih =>
    rw [attach,List.count_append,ih,List.count_replicate,List.cons_append,List.count_cons]
    by_cases h : j = i <;> simp [h,add_mul,add_comm]

theorem Plan.perm (h : Plan n S t I) (a : ∀ i ∈ L, 0 < i) (b : L.sum = n) :
    (attach L.count (expandAt L.count t) I).Perm L := by
  apply List.perm_iff_count.mpr
  intro i
  rw [attach_count]
  by_cases w : i ∈ L
  · have k := (h.cover i).mpr ⟨a i w,(List.le_sum_of_mem w).trans_eq b⟩
    rw [List.count_eq_one_of_mem h.unique k,one_mul]
  · simp [List.count_eq_zero_of_not_mem w]

theorem Plan.near (v : 0 < u) (h : Plan n (2*u) t I)
    (a : ∀ i ∈ L, 0 < i) (b : L.sum = n) :
    Near (n^2/u) (tensor n L []) (estimatedTerm n u L.count t I) := by
  have p := h.perm a b
  have y := estimate_near v h.adm h.short h.large (p.sum_eq.trans b)
  have z : tensor n (attach L.count (expandAt L.count t) I) [] = tensor n L [] := by
    simp only [tensor,List.append_nil,p.sum_eq,energy_perm p,z_perm p]
  rwa [z] at y

theorem approximation_exists (v : 0 < u) (a : u ≤ n) :
    ∃ t I, Plan n (2*u) t I ∧ ∀ L : List ℕ, (∀ i ∈ L, 0 < i) → L.sum = n →
      Near (n^2/u) (tensor n L []) (estimatedTerm n u L.count t I) := by
  obtain ⟨r,J,h⟩ := plan_exists (v.trans_le a) (show 0 < 2*u by omega)
  exact ⟨r,J,h,fun _ => h.near v⟩

end
end GraphCounts.BitLayer.OnePass.Cut
