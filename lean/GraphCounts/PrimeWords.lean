import GraphCounts.OrderCount

/-! The first differing prime can be deleted from the larger word
when computing a gcd. The common prefix may contain that same prime. -/
namespace GraphCounts.BitLayer.OnePass.Cut
abbrev Word := List ℕ

def Valid (w : Word) :=
  (∀ p ∈ w, Nat.Prime p) ∧ w.Pairwise (· ≥ ·)

def word (n : ℕ) := n.primeFactorsList.reverse

theorem word_valid (n : ℕ) : Valid (word n) := by
  constructor
  · exact fun _ h => Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp h)
  · exact List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted n)

theorem word_prod {n : ℕ} (h : 0 < n) : (word n).prod = n := by
  rw [word,List.prod_reverse,Nat.prod_primeFactorsList h.ne']

variable {w v : Word} {p x : ℕ}

theorem tail_valid (h : Valid (p::w)) : Valid w :=
  ⟨(List.forall_mem_cons.mp h.1).2,(List.pairwise_cons.mp h.2).2⟩

theorem head_prime (h : Valid (p::w)) : Nat.Prime p :=
  (List.forall_mem_cons.mp h.1).1

theorem prime_factor (h : Valid w) (a : Nat.Prime x) (b : x ∣ w.prod) : x ∈ w := by
  induction w with
  | nil => exact (a.not_dvd_one b).elim
  | cons p w ih =>
    rcases a.dvd_mul.mp b with u|u
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq a (head_prime h)).mp u))
    · exact List.mem_cons.mpr (.inr (ih (tail_valid h) u))

theorem below_head (h : Valid w) (l : w.headD 0 < p) (a : Nat.Prime p) :
    ¬p ∣ w.prod := by
  intro e
  have t := prime_factor h a e
  cases w with
  | nil => simp at t
  | cons x w =>
    simp only [List.headD_cons] at l
    rcases List.mem_cons.mp t with rfl|u
    · omega
    · exact (not_le_of_gt l) ((List.pairwise_cons.mp h.2).1 _ u)

theorem delete_prime (h : Valid (p::w)) (g : Valid v) (l : v.headD 0 < p) :
    Nat.gcd (p::w).prod v.prod = Nat.gcd w.prod v.prod :=
  Nat.Coprime.gcd_mul_left_cancel _ ((head_prime h).coprime_iff_not_dvd.mpr
    (below_head g l (head_prime h)))

theorem head_le (l : v ≤ w) : v.headD 0 ≤ w.headD 0 := by
  rcases l.eq_or_lt with e|e
  · rw [e]
  cases List.lex_lt.mpr e with
  | nil => exact Nat.zero_le _
  | rel h => exact Nat.le_of_lt h
  | cons _ => exact le_rfl

theorem tail_lt {u : Word} (l : (p::w) < u) (a : u.headD 0 = p) : w < u.tail := by
  cases u with
  | nil => cases List.lex_lt.mpr l
  | cons y u =>
    simp only [List.headD_cons] at a
    subst y
    exact List.lex_lt.mp (List.lex_cons_iff.mp (List.lex_lt.mpr l))

end GraphCounts.BitLayer.OnePass.Cut
