import GraphCounts.PrimeProject

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical

noncomputable section

abbrev Profile (X n : ℕ) (q : Word) :=
  (Fin (n/(X+1)) → Option (Fin (n+1))) ×
    ↥(smoothBags n (level q+1) (level q)) × DeepBucket X n × DeepCode X n q.tail

def profile (X n : ℕ) (q : Word) (L : List ℕ) : Profile X n q :=
  let H := (small X L).map word
  let B := smoothBags n (level q+1) (level q)
  let Z : Histogram := 0
  have hz : Z ∈ B := (smooth_mem (level_pos q)).mpr (by simp [Z])
  let A : ↥B := if h : Past n q L then
    ⟨projected (level q) H,project_member (prepare h X).1 (small_weight h X)⟩ else ⟨Z,hz⟩
  (bigKey X n L,A,(sketch X n q H).2)

theorem profile_card (X n : ℕ) (q : Word) :
    Fintype.card (Profile X n q) =
      (n+2)^(n/(X+1)) * ((smoothBags n (level q+1) (level q)).card *
        (n+1)^((deepBins X).card * (1+2*(q.tail.length+1)))) := by
  simp only [Profile,DeepCode,DeepBucket,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_option,Fintype.card_coe,← pow_add,← pow_mul]
  congr 3
  ring

variable {X n j : ℕ} {L R : List ℕ} {q : Word}

theorem profile_main (a : Past n q L) (X : ℕ) :
    (profile X n q L).2.1.val = projected (level q) ((small X L).map word) := by
  simp [profile,a]

theorem profile_sound (a : Past n q L) (b : Past n q R)
    (e : profile X n q L = profile X n q R) (h : 0 < j) (l : word j ≤ q) :
    F j L = F j R := by
  obtain ⟨y,z⟩ := prepare a X
  obtain ⟨v,w⟩ := prepare b X
  rw [split_query X j L,split_query X j R,big_eq a.size b.size (X := X) (congrArg Prod.fst e),
    ← read_words h a,← read_words h b]
  apply congrArg (_ + ·)
  have r := congrArg Prod.snd (congrArg Prod.snd e)
  apply read_answers y v z w (X := X) r _ (word_valid _) l
  rw [← project_read y (word_valid _) l,← project_read v (word_valid _) l,
    ← profile_main a,← profile_main b,e]

def peak (n : ℕ) := (range (n+5)).sup fun p =>
  if p = 0 then 0 else (smoothBags n (p+1) p).card

theorem level_bound {t : ℕ} {P Q : List ℕ} (e : BulkDP.order n = P ++ t::Q) :
    (smoothBags n (level (boundary t)+1) (level (boundary t))).card ≤ peak n := by
  have g : t ∈ BulkDP.order n := by rw [e]; simp
  have p : (BulkDP.order n).Perm (List.range' 2 (n+3)) := List.mergeSort_perm _ _
  obtain ⟨i,h,l⟩ := List.mem_range'.mp (p.mem_iff.mp g)
  have z : level (boundary t) < n+5 := by
    unfold level boundary
    split
    · simp
    · have u := word_prod (show 0 < t by omega)
      have a := word_valid t
      generalize word t = w at u a ⊢
      cases w with
      | nil => simp
      | cons x w =>
        have b := List.prod_pos (fun y hy => ((tail_valid a).1 y hy).pos)
        have c := Nat.le_mul_of_pos_right x b
        rw [List.prod_cons] at u
        simp only [List.headD_cons]
        omega
  have r := le_sup (s := range (n+5)) (f := fun p =>
    if p = 0 then 0 else (smoothBags n (p+1) p).card) (mem_range.mpr z)
  simpa only [if_neg (level_pos _).ne'] using r

end
end GraphCounts.BitLayer.OnePass.Cut
