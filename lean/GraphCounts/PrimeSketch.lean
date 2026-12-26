import GraphCounts.PrimeBins

namespace GraphCounts.BitLayer.OnePass.Cut

abbrev Code (X n : ℕ) (q : Word) := Fin (q.length+1) → Bucket X n × Bucket X n

def encode (X n : ℕ) : (q : Word) → History → Code X n q
  | [],H => fun _ => (pack X n H,pack X n H)
  | p::q,H => Fin.cases (pack X n H,pack X n (rest p H)) (encode X n q (ties p H))

theorem code_card (X n : ℕ) (q : Word) :
    Fintype.card (Code X n q) = (n+1)^(2*(bins X).card*(q.length+1)) := by
  simp only [Code,Bucket,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,← pow_add,← pow_mul,two_mul]

variable {H J : History} {X n : ℕ} {q v : Word}

theorem zero_query (H : History) : query [] H = (tails H).card := by
  simp [query,tails]

theorem same_answers (a : left q H) (b : left q J) (h : Small X n H)
    (g : Small X n J) (e : encode X n q H = encode X n q J)
    (u : Valid v) (l : v ≤ q) : query v H = query v J := by
  induction q generalizing H J v with
  | nil =>
    have r := congrArg Prod.fst (congrFun e 0)
    rcases l.eq_or_lt with c|c
    · rw [c,zero_query,zero_query,pack_eq h g r]
    · cases List.lex_lt.mpr c
  | cons p q ih =>
    have f : pack X n H = pack X n J := congrArg Prod.fst (congrFun e 0)
    have y : pack X n (rest p H) = pack X n (rest p J) :=
      congrArg Prod.snd (congrFun e 0)
    have w : encode X n q (ties p H) = encode X n q (ties p J) := by
      funext j
      exact congrFun e j.succ
    cases v with
    | nil => rw [zero_query,zero_query,pack_eq h g f]
    | cons x v =>
      have t : x ≤ p := head_le l
      rcases t.eq_or_lt with rfl|r
      · have z : v ≤ q := by
          rcases l.eq_or_lt with l|l
          · exact (List.cons.inj l).2.le
          · exact (List.lex_lt.mp (List.lex_cons_iff.mp (List.lex_lt.mpr l))).le
        rw [tie_query a u,tie_query b u,pack_eq (small_rest h _) (small_rest g _) y,
          ih (tied_left a) (tied_left b) (small_ties h a) (small_ties g b) w (tail_valid u) z]
      · have k : (x::v).headD 0 < (p::q).headD 0 := r
        rw [strict_query a u k,strict_query b u k,pack_eq h g f]

end GraphCounts.BitLayer.OnePass.Cut
