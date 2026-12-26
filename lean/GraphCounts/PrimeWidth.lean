import GraphCounts.PrimeLarge

/-! A finite encoding at any cut in decreasing prime-word order.
The statement bounds the number of different future gcd vectors. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Decode Finset

structure Past (n : ℕ) (q : Word) (L : List ℕ) : Prop where
  size : L.sum ≤ n
  valid : ∀ x ∈ L, 0 < x ∧ q < word x

abbrev Key (X n : ℕ) (q : Word) :=
  (Fin (n/(X+1)) → Option (Fin (n+1))) × Code X n q

def key (X n : ℕ) (q : Word) (L : List ℕ) : Key X n q :=
  (bigKey X n L,encode X n q ((small X L).map word))

theorem key_card (X n : ℕ) (q : Word) :
    Fintype.card (Key X n q) =
      (n+2)^(n/(X+1)) * (n+1)^(2*(bins X).card*(q.length+1)) := by
  rw [Fintype.card_prod,code_card,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_fin]

variable {q : Word} {n X j : ℕ} {L R : List ℕ}

theorem prepare (a : Past n q L) (X : ℕ) :
    left q ((small X L).map word) ∧ Small X n ((small X L).map word) := by
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact ⟨word_valid x,(a.valid x (List.mem_filter.mp hx).1).2⟩
  constructor
  · have b := Excess.sum_floor (L := L) (b := 1) (fun i hi => (a.valid i hi).1)
    rw [List.length_map]
    rw [mul_one] at b
    exact (List.length_filter_le _ _).trans (b.trans a.size)
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  obtain ⟨b,c⟩ := List.mem_filter.mp hx
  obtain ⟨u,v⟩ := a.valid x b
  refine ⟨word_valid _,fun e => ?_,(word_prod u).trans_le (of_decide_eq_true c)⟩
  rw [e] at v
  cases List.lex_lt.mpr v

theorem read_words (h : 0 < j) (a : Past n q L) (X : ℕ) :
    query (word j) ((small X L).map word) = F j (small X L) := by
  rw [query,F,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have u := (a.valid x (List.mem_filter.mp hx).1).1
  simp [word_prod u,word_prod h,Nat.gcd_comm]

theorem key_sound (a : Past n q L) (b : Past n q R)
    (e : key X n q L = key X n q R) (h : 0 < j) (l : word j ≤ q) : F j L = F j R := by
  obtain ⟨y,z⟩ := prepare a X
  obtain ⟨v,w⟩ := prepare b X
  rw [split_query X j L,split_query X j R,big_eq a.size b.size (X := X) (congrArg Prod.fst e),
    ← read_words h a,← read_words h b]
  apply congrArg (_ + ·)
  exact same_answers y v z w (congrArg Prod.snd e) (word_valid _) l

theorem width (X : ℕ) (A : Finset (List ℕ)) (p : ∀ L ∈ A, Past n q L)
    (distinct : ∀ L ∈ A, ∀ R ∈ A, (∀ j, 0 < j → word j ≤ q → F j L = F j R) → L = R) :
    A.card ≤ (n+2)^(n/(X+1)) * (n+1)^(2*(bins X).card*(q.length+1)) := by
  rw [← key_card]
  have inj : Set.InjOn (key X n q) A := by
    intro L a R b e
    exact distinct _ a _ b (fun _ h l => key_sound (p _ a) (p _ b) e h l)
  rw [← card_image_of_injOn inj]
  exact card_le_univ _

end GraphCounts.BitLayer.OnePass.Cut
