import GraphCounts.PrimeRepeat

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

abbrev Sketch (X n : ℕ) (q : Word) :=
  Bucket X n × DeepBucket X n × DeepCode X n q.tail

def sketch (X n : ℕ) (q : Word) (H : History) : Sketch X n q :=
  let p := q.headD 0
  let T := ties p H
  (pack X n H,deepPack X n (starts p T),deepEncode X n q.tail T)

theorem sketch_card (X n : ℕ) (q : Word) :
    Fintype.card (Sketch X n q) =
      (n+1)^((bins X).card + (deepBins X).card * (1+2*(q.tail.length+1))) := by
  simp only [Sketch,DeepCode,Bucket,DeepBucket,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,← pow_add,← pow_mul]
  congr 1
  ring

variable {X n p j : ℕ} {H J : History} {q v : Word} {L R : List ℕ}

theorem starts_small (h : Small X n H) (p : ℕ) : Small X n (starts p H) :=
  ⟨(List.length_filter_le _ _).trans h.length,fun _ u => h.ok _ (List.mem_filter.mp u).1⟩

theorem read_answers (a : left q H) (b : left q J) (h : Small X n H)
    (g : Small X n J) (e : (sketch X n q H).2 = (sketch X n q J).2)
    (f : read v (tails H) = read v (tails J))
    (u : Valid v) (l : v ≤ q) : query v H = query v J := by
  cases v with
  | nil => simpa [query,read,tails,Function.comp_def] using f
  | cons x v =>
    cases q with
    | nil =>
      have t := head_le l
      have z := (head_prime u).pos
      simp at t
      omega
    | cons p q =>
      have t : x ≤ p := head_le l
      rcases t.eq_or_lt with rfl|r
      · have z : v ≤ q := by
          rcases l.eq_or_lt with l|l
          · exact (List.cons.inj l).2.le
          · exact (List.lex_lt.mp (List.lex_cons_iff.mp (List.lex_lt.mpr l))).le
        have s := small_ties h a
        have t := small_ties g b
        apply root_tie_read a b u f
        · have r := starts_small s x
          have k := starts_small t x
          exact pack_eq r k (deep_unpack r k (deep_filter (deeper h x) _)
            (deep_filter (deeper g x) _) (congrArg Prod.fst e))
        · apply same_answers (tied_left a) (tied_left b) s t _ (tail_valid u) z
          exact deep_answers (tied_left a) (tied_left b) s t (deeper h x) (deeper g x)
            (congrArg Prod.snd e)
      · have k : (x::v).headD 0 < (p::q).headD 0 := r
        rw [strict_query a u k,strict_query b u k,f]

theorem sketch_answers (a : left q H) (b : left q J) (h : Small X n H)
    (g : Small X n J) (e : sketch X n q H = sketch X n q J)
    (u : Valid v) (l : v ≤ q) : query v H = query v J := by
  exact read_answers a b h g (congrArg Prod.snd e)
    (congrArg (read v) (pack_eq h g (congrArg Prod.fst e))) u l

abbrev Compact (X n : ℕ) (q : Word) :=
  (Fin (n/(X+1)) → Option (Fin (n+1))) × Sketch X n q

def compact (X n : ℕ) (q : Word) (L : List ℕ) : Compact X n q :=
  (bigKey X n L,sketch X n q ((small X L).map word))

theorem compact_card (X n : ℕ) (q : Word) :
    Fintype.card (Compact X n q) =
      (n+2)^(n/(X+1)) *
      (n+1)^((bins X).card + (deepBins X).card * (1+2*(q.tail.length+1))) := by
  rw [Fintype.card_prod,sketch_card,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_fin]

theorem compact_sound (a : Past n q L) (b : Past n q R)
    (e : compact X n q L = compact X n q R) (h : 0 < j) (l : word j ≤ q) : F j L = F j R := by
  obtain ⟨y,z⟩ := prepare a X
  obtain ⟨v,w⟩ := prepare b X
  rw [split_query X j L,split_query X j R,big_eq a.size b.size (X := X) (congrArg Prod.fst e),
    ← read_words h a,← read_words h b]
  apply congrArg (_ + ·)
  exact sketch_answers y v z w (congrArg Prod.snd e) (word_valid _) l

end GraphCounts.BitLayer.OnePass.Cut
