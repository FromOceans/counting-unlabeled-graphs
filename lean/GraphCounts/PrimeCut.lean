import GraphCounts.PrimeWords

/-! At one depth store all tails and the tails of strict head winners.
Only ties descend to the next depth. -/
namespace GraphCounts.BitLayer.OnePass.Cut
abbrev History := List Word
abbrev Histogram := Multiset ℕ

def ties (p : ℕ) (H : History) :=
  (H.filter (fun w => w.headD 0 == p)).map List.tail

def rest (p : ℕ) (H : History) :=
  H.filter (fun w => w.headD 0 != p)

def tails (H : History) : Histogram := (H.map (fun w => w.tail.prod) : Multiset ℕ)

def query (v : Word) (H : History) := (H.map fun w => Nat.gcd w.prod v.prod).sum

def read (v : Word) (A : Histogram) := (A.map (fun t => Nat.gcd t v.prod)).sum

def left (q : Word) (H : History) := ∀ w ∈ H, Valid w ∧ q < w

variable {p : ℕ} {q v : Word} {H : History}

theorem tied_left (h : left (p::q) H) : left q (ties p H) := by
  intro w hw
  obtain ⟨u,a,rfl⟩ := List.mem_map.mp hw
  obtain ⟨e,g⟩ := List.mem_filter.mp a
  obtain ⟨u1,u2⟩ := h u e
  refine ⟨?_,tail_lt u2 (beq_iff_eq.mp g)⟩
  cases u with
  | nil => cases List.lex_lt.mpr u2
  | cons _ _ => exact tail_valid u1

theorem strict_query (h : left q H) (g : Valid v) (l : v.headD 0 < q.headD 0) :
    query v H = read v (tails H) := by
  simp only [query,read,tails,Multiset.map_coe,Multiset.sum_coe,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  obtain ⟨u,t⟩ := h w hw
  have b := l.trans_le (head_le t.le)
  cases w with
  | nil => exact (Nat.not_lt_zero _ b).elim
  | cons x w => exact delete_prime u g b

theorem tie_query (h : left (p::q) H) (g : Valid (p::v)) :
    query (p::v) H = read (p::v) (tails (rest p H)) + p*query v (ties p H) := by
  induction H with
  | nil => simp [query,read,tails,rest,ties]
  | cons w H ih =>
    obtain ⟨⟨u,l⟩,a⟩ := List.forall_mem_cons.mp h
    have e := ih a
    cases w with
    | nil => cases List.lex_lt.mpr l
    | cons x w =>
      have t : p ≤ x := head_le l.le
      simp only [query,read,tails,rest,ties,Multiset.map_coe,Multiset.sum_coe] at e ⊢
      by_cases b : x = p
      · subst x
        simp only [List.filter_cons,List.headD_cons,beq_self_eq_true,bne_self_eq_false,
          Bool.false_eq_true,↓reduceIte,List.map_cons,List.tail_cons,List.sum_cons,
          List.prod_cons,Nat.gcd_mul_left,mul_add]
        rw [List.prod_cons] at e
        rw [e]
        omega
      · have z := delete_prime u g (show (p::v).headD 0 < x by simpa using (show p < x by omega))
        simp only [List.filter_cons,List.headD_cons,beq_iff_eq,b,bne_iff_ne,ne_eq,
          not_false_eq_true,↓reduceIte,List.map_cons,List.tail_cons,List.sum_cons,z]
        rw [e,add_assoc]

end GraphCounts.BitLayer.OnePass.Cut
