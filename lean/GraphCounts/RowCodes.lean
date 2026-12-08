import GraphCounts.RowWeights

/-! Encode a row by one prime per coordinate. Coordinates outside the
schema are ignored, including when comparing rows of different schemas. -/
namespace GraphCounts.Decode.Row
open Finset
variable {ι α : Type} [DecidableEq ι] [DecidableEq α]

def graph (S : Finset ι) (x : ι → α) := S.image (fun i => (i,x i))

theorem mem_graph {S : Finset ι} {x : ι → α} {i : ι} {a : α} :
    (i,a) ∈ graph S x ↔ i ∈ S ∧ x i = a := by
  simp [graph]

theorem graph_inter (S T : Finset ι) (x y : ι → α) :
    graph S x ∩ graph T y = graph ((S ∩ T).filter (fun i => x i = y i)) x := by
  ext ⟨i,a⟩
  simp only [mem_inter,mem_graph,mem_filter]
  grind

variable (p : ι × α → ℕ)

def code (S : Finset ι) (x : ι → α) := ∏ i ∈ S, p (i,x i)

theorem code_graph (S : Finset ι) (x : ι → α) :
    code p S x = ∏ z ∈ graph S x, p z := by
  unfold graph
  rw [prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  rfl

variable (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
include pr inj

theorem prime_product_gcd (A B : Finset (ι × α)) :
    Nat.gcd (∏ z ∈ A, p z) (∏ z ∈ B, p z) = ∏ z ∈ A ∩ B, p z := by
  let C := A ∩ B
  have h : Nat.Coprime (∏ z ∈ A \ C, p z) (∏ z ∈ B \ C, p z) := by
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j hj
    apply (Nat.coprime_primes (pr i) (pr j)).mpr
    intro e
    obtain rfl := inj e
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩)
  have ha : C ⊆ A := inter_subset_left
  have hb : C ⊆ B := inter_subset_right
  rw [← prod_sdiff (f := p) ha,← prod_sdiff (f := p) hb,Nat.gcd_mul_right,h.gcd_eq_one]
  simp [C]

theorem code_gcd (S T : Finset ι) (x y : ι → α) :
    Nat.gcd (code p S x) (code p T y) =
      code p ((S ∩ T).filter (fun i => x i = y i)) x := by
  rw [code_graph,code_graph,prime_product_gcd p pr inj,graph_inter,← code_graph]

theorem divides_code (S : Finset ι) (x : ι → α) (i : ι) (a : α) :
    p (i,a) ∣ code p S x ↔ i ∈ S ∧ x i = a := by
  rw [code_graph,← mem_graph]
  constructor
  · intro hd
    by_contra hn
    have hc : Nat.Coprime (p (i,a)) (∏ z ∈ graph S x, p z) := by
      apply Nat.Coprime.prod_right
      intro z hz
      exact (Nat.coprime_primes (pr _) (pr _)).mpr fun e => hn (inj e ▸ hz)
    exact (pr _).ne_one (hc.eq_one_of_dvd hd)
  · exact dvd_prod_of_mem p

theorem code_eq_iff (S : Finset ι) (x y : ι → α) :
    code p S x = code p S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro he i hi
    have hd := (divides_code p pr inj S x i (x i)).mpr ⟨hi,rfl⟩
    rw [he] at hd
    exact ((divides_code p pr inj S y i (x i)).mp hd).2.symm
  · intro h
    exact prod_congr rfl fun i hi => by rw [h i hi]

end GraphCounts.Decode.Row

namespace GraphCounts.Decode.Row
open Finset Mark
variable {ι α β γ : Type} [DecidableEq ι] [DecidableEq α]
variable (p : ι × α → ℕ) (S T : Finset ι)
variable (L : Finset β) (R : Finset γ) (x : β → ι → α) (y : γ → ι → α)

noncomputable def encoded (U : Finset β) (f : β → ι → α) :=
  U.toList.map (fun b => code p S (f b))

omit [DecidableEq ι] [DecidableEq α] in
theorem encoded_G :
    G (encoded p S L x) (encoded p T R y) =
      ∑ z ∈ L ×ˢ R, Nat.gcd (code p S (x z.1)) (code p T (y z.2)) := by
  classical
  rw [sum_product]
  unfold G encoded F
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ L.nodup_toList,toList_toFinset]
  apply sum_congr rfl
  intro b _
  rw [← List.sum_toFinset _ R.nodup_toList,toList_toFinset]

/-- Bounds are required on products over coordinate subsets, independently
of the pairs in the two tables. Rows are indexed, so duplicates contribute. -/
theorem agreement_floor (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
    {base err : ℕ} (budget : L.card * R.card * err < base)
    (full : ∀ b ∈ L, base ≤ code p (S ∩ T) (x b) ∧ code p (S ∩ T) (x b) ≤ base + err)
    (small : ∀ b ∈ L, ∀ U ⊂ S ∩ T, code p U (x b) ≤ err) :
    G (encoded p S L x) (encoded p T R y) / base =
      ((L ×ˢ R).filter (fun z => ∀ i ∈ S ∩ T, x z.1 i = y z.2 i)).card := by
  rw [encoded_G]
  apply agreement _ _ _ (by rw [card_product]; exact budget)
  rintro ⟨b,c⟩ h
  have hb := (mem_product.mp h).1
  simp only [code_gcd p pr inj]
  split
  · next he =>
      rw [filter_true_of_mem he]
      exact full b hb
  · next he =>
      simp only [zero_le,true_and,zero_add]
      apply small b hb
      refine ⟨filter_subset _ _,fun hsub => he ?_⟩
      exact fun i hi => (mem_filter.mp (hsub hi)).2

end GraphCounts.Decode.Row
