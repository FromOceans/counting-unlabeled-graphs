import GraphCounts.Partitions
import GraphCounts.Marked

/-! Deleting the marked length is a bijection on partitions. Work with
multisets to avoid introducing any order or multiplicity of representatives. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode

abbrev Shape := Multiset ℕ
def types (n c : ℕ) : Finset Shape :=
  ((univ : Finset (Nat.Partition n)).filter (fun P => P.parts.card = c)).image (·.parts)

def Positive (m : Shape) := ∀ x ∈ m, 0 < x

theorem mem_types {n c : ℕ} {m : Shape} :
    m ∈ types n c ↔ Positive m ∧ m.sum = n ∧ m.card = c := by
  constructor
  · intro h
    obtain ⟨P,hp,rfl⟩ := mem_image.mp h
    exact ⟨fun _ hx => P.parts_pos hx,P.parts_sum,(mem_filter.mp hp).2⟩
  · rintro ⟨hp,hs,hc⟩
    exact mem_image.mpr ⟨⟨m,fun {_} h => hp _ h,hs⟩,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩

def number (m : Shape) := m.sum.factorial / z m.toList
def wt (m : Shape) := number m * 2^energy m.toList

theorem number_z {m : Shape} (h : Positive m) : number m * z m.toList = m.sum.factorial := by
  let P : Nat.Partition m.sum := ⟨m,fun {_} hx => h _ hx,rfl⟩
  have he : (classOf P).card * z m.toList = m.sum.factorial := class_formula P
  exact Nat.div_mul_cancel ⟨(classOf P).card,by rw [mul_comm,he]⟩

theorem z_pos {m : Shape} (h : Positive m) : 0 < z m.toList := by
  have he := number_z h
  by_contra! hn
  rw [show z m.toList = 0 by omega,mul_zero] at he
  exact (Nat.factorial_pos _).ne he

theorem A_types (n c : ℕ) : A n c = ∑ m ∈ types n c, wt m := by
  rw [A_partition,types,sum_image (fun _ _ _ _ h => Nat.Partition.ext h)]
  apply sum_congr rfl
  intro P _
  simp only [wt,number,typeWeight,P.parts_sum]

def strip (d : ℕ) (m : Shape) := m.filter (fun x => x ≠ d)
def addBack (d r : ℕ) (m : Shape) := Multiset.replicate r d + m
def rest (n c d b : ℕ) :=
  (types (n-d*(c-b)) b).filter (fun m => d ∉ m ∧ d*(c-b) ≤ n)

theorem strip_decomp (d : ℕ) (m : Shape) : addBack d (m.count d) (strip d m) = m := by
  unfold addBack strip
  rw [← Multiset.filter_eq']
  exact Multiset.filter_add_not _ _

theorem strip_addBack {m : Shape} {d : ℕ} (h : d ∉ m) (r : ℕ) :
    strip d (addBack d r m) = m := by
  unfold strip addBack
  rw [Multiset.filter_add,Multiset.filter_eq_nil.mpr (by
    intro x hx; rw [Multiset.eq_of_mem_replicate hx]; simp),zero_add]
  exact Multiset.filter_eq_self.mpr fun x hx he => h (he ▸ hx)

theorem addBack_sum (m : Shape) (d r : ℕ) : (addBack d r m).sum = d*r + m.sum := by
  simp [addBack,Multiset.sum_replicate,mul_comm]

theorem addBack_card (m : Shape) (d r : ℕ) : (addBack d r m).card = r + m.card := by
  simp [addBack]

theorem positive_addBack {d : ℕ} {m : Shape} (hd : 0 < d) (h : Positive m) (r : ℕ) :
    Positive (addBack d r m) := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · rwa [Multiset.eq_of_mem_replicate hx]
  · exact h _ hx

theorem strip_eq {m : Shape} {n c d b : ℕ} (hm : m ∈ types n c)
    (hb : (strip d m).card = b) :
    strip d m ∈ rest n c d b ∧ addBack d (c-b) (strip d m) = m := by
  obtain ⟨hp,hs,hc⟩ := mem_types.mp hm
  have he := strip_decomp d m
  have hcard := congrArg Multiset.card he
  rw [addBack_card,hb,hc] at hcard
  rw [show m.count d = c-b by omega] at he
  have hsum := congrArg Multiset.sum he
  rw [addBack_sum,hs] at hsum
  refine ⟨mem_filter.mpr ⟨mem_types.mpr ⟨?_,by omega,hb⟩,?_,by omega⟩,he⟩
  · exact fun x hx => hp x (Multiset.mem_filter.mp hx).1
  · exact fun hx => (Multiset.mem_filter.mp hx).2 rfl

theorem rest_sum {n c d b : ℕ} (hd : 0 < d) (hb : b ≤ c) (f : Shape → ℕ) :
    (∑ m ∈ (types n c).filter (fun m => (strip d m).card = b), f m) =
      ∑ R ∈ rest n c d b, f (addBack d (c-b) R) := by
  symm
  apply sum_bij (fun R _ => addBack d (c-b) R)
  · intro R hR
    obtain ⟨hm,hn,hle⟩ := mem_filter.mp hR
    obtain ⟨hp,hs,hc⟩ := mem_types.mp hm
    rw [mem_filter,strip_addBack hn,mem_types,addBack_sum,addBack_card]
    exact ⟨⟨positive_addBack hd hp _,by omega,by omega⟩,hc⟩
  · exact fun _ _ _ _ he => add_left_cancel he
  · intro m hm
    obtain ⟨hm,hb⟩ := mem_filter.mp hm
    exact ⟨strip d m,(strip_eq hm hb).1,(strip_eq hm hb).2⟩
  · exact fun _ _ => rfl

theorem decompose (n c d : ℕ) (hd : 0 < d) (f : Shape → ℕ) :
    (∑ m ∈ types n c, f m) =
      ∑ b ∈ range (c+1), ∑ R ∈ rest n c d b, f (addBack d (c-b) R) := by
  have h (m) (hm : m ∈ types n c) : (strip d m).card ∈ range (c+1) := by
    have ha : (strip d m).card ≤ m.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have := (mem_types.mp hm).2.2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun m => (strip d m).card) h f]
  exact sum_congr rfl (fun b hb => rest_sum hd (by have := mem_range.mp hb; omega) f)

end
end GraphCounts.Mark
