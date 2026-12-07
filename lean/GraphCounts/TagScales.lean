import GraphCounts.Cells

namespace GraphCounts.Decode
open Finset
variable {k : ℕ} {p : ℕ → ℕ} {L : Fin k → List ℕ}

def groupScale (p : ℕ → ℕ) (i : Fin k) := tagProduct p ((range k).erase i.val)
def groupAt (p : ℕ → ℕ) (L : Fin k → List ℕ) (i : Fin k) : GroupData :=
  ⟨groupScale p i,L i⟩
def common (p : ℕ → ℕ) (i j : Fin k) :=
  tagProduct p (((range k).erase i.val).erase j.val)

theorem split_scale (p : ℕ → ℕ) {i j : Fin k} (h : i ≠ j) :
    groupScale p i = common p i j * p j ∧ groupScale p j = common p i j * p i := by
  unfold groupScale common tagProduct
  constructor
  · exact (prod_erase_mul _ p (mem_erase.mpr ⟨Ne.symm (Fin.val_ne_of_ne h),
      mem_range.mpr j.isLt⟩)).symm
  · rw [erase_right_comm]
    exact (prod_erase_mul _ p (mem_erase.mpr ⟨Fin.val_ne_of_ne h,mem_range.mpr i.isLt⟩)).symm

structure GroupTags (p : ℕ → ℕ) (L : Fin k → List ℕ) : Prop where
  prime : ∀ i : Fin k, (p i).Prime
  distinct : Function.Injective (fun i : Fin k => p i)
  positive : ∀ i, ∀ x ∈ L i, 0 < x
  small : ∀ i j : Fin k, ∀ x ∈ L i, x < p j

theorem scale_gcd (w : GroupTags p L) (i j : Fin k) :
    Nat.gcd (groupScale p i) (groupScale p j) = common p i j := by
  by_cases h : i = j
  · subst j
    simp [common,groupScale]
  obtain ⟨ha,hb⟩ := split_scale p h
  have hp := (Nat.coprime_primes (w.prime j) (w.prime i)).mpr
    (fun he => h (w.distinct he.symm))
  rw [ha,hb,Nat.gcd_mul_left,hp.gcd_eq_one,mul_one]

theorem tags_compatible (w : GroupTags p L) {i j : Fin k} (h : i ≠ j) :
    Compatible (groupAt p L i) (groupAt p L j) := by
  obtain ⟨ha,hb⟩ := split_scale p h
  have hp := (Nat.coprime_primes (w.prime j) (w.prime i)).mpr
    (fun he => h (w.distinct he.symm))
  have hc (a : Fin k) (x : ℕ) (hx : x ∈ L a) : (p a).Coprime x :=
    (w.prime a).coprime_iff_not_dvd.mpr fun hd =>
      (w.positive a x hx).ne (Nat.eq_zero_of_dvd_of_lt hd (w.small a a x hx)).symm
  unfold Compatible groupAt
  simp only [scale_gcd w]
  exact ⟨p j,p i,ha,hb,hp,hc j,hc i⟩

def productCode (p : ℕ → ℕ) (L : Fin k → List ℕ) : List (Fin k) → ℕ
  | [] => 0
  | i::is => groupScale p i * G (L i) (L i) +
      2*(is.map (fun j => common p i j * G (L i) (L j))).sum + productCode p L is

theorem merged_product (w : GroupTags p L) (is : List (Fin k)) (hn : is.Nodup) :
    2*energy (merged (is.map (groupAt p L))) + oddCount (merged (is.map (groupAt p L))) =
      productCode p L is := by
  have ok : (is.map (groupAt p L)).Pairwise Compatible := by
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hn).imp (fun h => tags_compatible w h)
  rw [mixed_energy _ ok]
  clear hn ok
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,matrixCode,productCode,ih,List.map_map]
    simp only [Function.comp_def,entry,groupAt,scale_gcd w]

theorem cell_scale (w : GroupTags p L) (a : Cell k) :
    cellWeight p a = Nat.gcd (groupScale p a.val.1) (groupScale p a.val.2) :=
  (scale_gcd w _ _).symm

def pairKey (i j : Fin k) : Cell k := ⟨(min i j,max i j),min_le_max⟩

def triangle : List (Fin k) → List (Cell k)
  | [] => []
  | i::is => pairKey i i :: (is.map (pairKey i) ++ triangle is)

theorem weighted_append (xs ys : List (ℕ × ℕ)) :
    weighted (xs++ys) = weighted xs + weighted ys := by
  induction xs with
  | nil => simp [weighted]
  | cons a xs ih =>
    obtain ⟨w,x⟩ := a
    rw [List.cons_append,weighted,weighted,ih,add_assoc]

theorem cross_cell (p : ℕ → ℕ) (L : Fin k → List ℕ) {i j : Fin k} (h : i ≠ j) :
    cellWeight p (pairKey i j) * cellDigit L (pairKey i j) =
      2*(common p i j * G (L i) (L j)) := by
  rcases le_total i j with hl|hl
  · simp [cellWeight,retained,pairKey,cellDigit,min_eq_left hl,max_eq_right hl,h,common]
    ring
  · simp [cellWeight,retained,pairKey,cellDigit,min_eq_right hl,max_eq_left hl,h.symm,common]
    rw [erase_right_comm,G_symm (L j)]
    ring

theorem triangle_code (p : ℕ → ℕ) (L : Fin k → List ℕ) (is : List (Fin k)) (hn : is.Nodup) :
    weighted ((triangle is).map (cellPair p L)) = productCode p L is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    have row (js : List (Fin k)) (hj : i ∉ js) :
        weighted ((js.map (pairKey i)).map (cellPair p L)) =
          2*(js.map (fun j => common p i j * G (L i) (L j))).sum := by
      induction js with
      | nil => simp [weighted]
      | cons j js hj' =>
        simp only [List.mem_cons,not_or] at hj
        rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,mul_add]
        change cellWeight p (pairKey i j) * cellDigit L (pairKey i j) + _ = _
        rw [cross_cell p L hj.1,hj' hj.2]
    rw [triangle,List.map_cons,List.map_append,productCode]
    unfold cellPair at *
    rw [weighted,weighted_append,row is hi,ih ht]
    simp [pairKey,cellWeight,retained,cellDigit,groupScale,add_assoc]

theorem triangle_mem (a : Cell k) (is : List (Fin k)) :
    a ∈ triangle is ↔ a.val.1 ∈ is ∧ a.val.2 ∈ is := by
  induction is with
  | nil => simp [triangle]
  | cons i is ih =>
    simp only [triangle,List.mem_cons,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (rfl | ⟨j,hj,rfl⟩ | h)
      · simp [pairKey]
      · rcases le_total i j with h|h
        · simp [pairKey,min_eq_left h,max_eq_right h,hj]
        · simp [pairKey,min_eq_right h,max_eq_left h,hj]
      · exact ⟨Or.inr h.1,Or.inr h.2⟩
    · have he : pairKey a.val.1 a.val.2 = a := by
        apply Subtype.ext
        simp [pairKey,min_eq_left a.property,max_eq_right a.property]
      rintro ⟨ha|ha,hb|hb⟩
      · exact Or.inl (by rw [ha,hb] at he; exact he.symm)
      · exact Or.inr (Or.inl ⟨_,hb,by rw [← ha]; exact he⟩)
      · exact Or.inr (Or.inl ⟨_,ha,by rw [← hb]; simpa [pairKey,min_comm,max_comm] using he⟩)
      · exact Or.inr (Or.inr ⟨ha,hb⟩)

theorem triangle_nodup (is : List (Fin k)) (hn : is.Nodup) : (triangle is).Nodup := by
  induction is with
  | nil => simp [triangle]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    have inj : Function.Injective (pairKey i) := by
      intro a b h
      have ha := congrArg (fun q : Cell k => q.val.1) h
      have hb := congrArg (fun q : Cell k => q.val.2) h
      simp only [pairKey] at ha hb
      rcases le_total i a with h|h <;> first
        | rw [min_eq_left h] at ha; rw [max_eq_right h] at hb
        | rw [min_eq_right h] at ha; rw [max_eq_left h] at hb
      all_goals rcases le_total i b with g|g
      all_goals first | rw [min_eq_left g] at ha; rw [max_eq_right g] at hb | rw [min_eq_right g] at ha; rw [max_eq_left g] at hb
      all_goals omega
    have dis (j : Fin k) : pairKey i j ∉ triangle is := by
      rw [triangle_mem]
      rcases le_total i j with h|h
      · simp [pairKey,min_eq_left h,hi]
      · simp [pairKey,max_eq_left h,hi]
    rw [triangle,List.nodup_cons,List.nodup_append]
    refine ⟨?_,ht.map inj,ih ht,?_⟩
    · rw [List.mem_append,not_or]
      exact ⟨fun h => by obtain ⟨j,hj,he⟩ := List.mem_map.mp h; exact hi (inj he ▸ hj),dis i⟩
    · intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact fun b hb he => dis j (he.symm ▸ hb)

theorem merged_decode {B n : ℕ} (w : GroupTags p L) (hw : TagWindow p k B (2*n^2))
    (hs : ∀ i, (L i).sum ≤ n) (is : List (Fin k)) (hn : is.Nodup) :
    readWeights ((orderCells (triangle is)).map (cellWeight p))
      (2*energy (merged (is.map (groupAt p L))) + oddCount (merged (is.map (groupAt p L)))) =
      (orderCells (triangle is)).map (cellDigit L) := by
  rw [merged_product w is hn,← triangle_code p L is hn]
  exact cells_decode hw L w.positive hs _ (triangle_nodup is hn)

end GraphCounts.Decode
