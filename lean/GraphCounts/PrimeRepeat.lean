import GraphCounts.PrimeDeep

/-! The first histogram can be shared by strict and tied queries.
Only a repeated leading prime needs a correction. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def starts (p : ℕ) (H : History) := H.filter (fun w => w.headD 0 == p)

def repeatSum (p : ℕ) (v : Word) (A : Histogram) :=
  (A.map (fun t => Nat.gcd (p*t) v.prod)).sum

variable {X n p : ℕ} {H J : History} {q v : Word}

theorem read_split (p : ℕ) (v : Word) (H : History) :
    read v (tails H) = read v (tails (rest p H)) + query v (ties p H) := by
  induction H with
  | nil => simp [read,tails,rest,query,ties]
  | cons w H ih =>
    simp only [read,tails,rest,query,ties,Multiset.map_coe,Multiset.sum_coe] at ih ⊢
    by_cases e : w.headD 0 = p
    · simp only [List.filter_cons,beq_iff_eq,bne_iff_ne,e,ne_eq,not_true_eq_false,
        ↓reduceIte,List.map_cons,List.sum_cons]
      omega
    · simp only [List.filter_cons,beq_iff_eq,bne_iff_ne,e,ne_eq,not_false_eq_true,
        ↓reduceIte,List.map_cons,List.sum_cons]
      omega

theorem correction (h : ∀ w ∈ H, Valid w ∧ w.headD 0 ≤ p) (g : Valid (p::v)) :
    query (p::v) H + repeatSum p v (tails (starts p H)) =
    query v H + repeatSum p (p::v) (tails (starts p H)) := by
  induction H with
  | nil => simp [query,repeatSum,tails,starts]
  | cons w H ih =>
    obtain ⟨⟨u,l⟩,a⟩ := List.forall_mem_cons.mp h
    have z := ih a
    simp only [query,repeatSum,tails,starts,Multiset.map_coe,Multiset.sum_coe] at z ⊢
    rcases l.eq_or_lt with e|e
    · have eq : w.prod = p*w.tail.prod := by
        cases w with
        | nil =>
          have t := (head_prime g).pos
          simp at e
          omega
        | cons x w => simp only [List.headD_cons] at e; simp [e]
      simp only [List.filter_cons,beq_iff_eq,e,↓reduceIte,List.map_cons,List.sum_cons,eq]
      omega
    · have eq : Nat.gcd w.prod (p::v).prod = Nat.gcd w.prod v.prod := by
        rw [Nat.gcd_comm,delete_prime g u e,Nat.gcd_comm]
      simp only [List.filter_cons,beq_iff_eq,e.ne,↓reduceIte,List.map_cons,List.sum_cons,eq]
      omega

theorem tie_heads (h : left (p::q) H) :
    ∀ w ∈ ties p H, Valid w ∧ w.headD 0 ≤ p := by
  intro w hw
  refine ⟨(tied_left h w hw).1,?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  obtain ⟨a,b⟩ := List.mem_filter.mp hu
  have e := beq_iff_eq.mp b
  obtain ⟨z,l⟩ := h _ a
  cases u with
  | nil => cases List.lex_lt.mpr l
  | cons x u =>
    simp only [List.headD_cons] at e
    subst x
    cases u with
    | nil => exact Nat.zero_le _
    | cons y u => exact (List.pairwise_cons.mp z.2).1 y (by simp)

theorem root_tie_read (a : left (p::q) H) (b : left (p::q) J) (g : Valid (p::v))
    (f : read (p::v) (tails H) = read (p::v) (tails J))
    (y : tails (starts p (ties p H)) = tails (starts p (ties p J)))
    (t : query v (ties p H) = query v (ties p J)) :
    query (p::v) H = query (p::v) J := by
  have h := correction (tie_heads a) g
  rw [y,t] at h
  have j := correction (tie_heads b) g
  have r := read_split p (p::v) H
  rw [f,read_split p (p::v) J] at r
  rw [tie_query a g,tie_query b g,t]
  omega

theorem root_tie (a : left (p::q) H) (b : left (p::q) J) (g : Valid (p::v))
    (f : tails H = tails J)
    (y : tails (starts p (ties p H)) = tails (starts p (ties p J)))
    (t : query v (ties p H) = query v (ties p J)) :
    query (p::v) H = query (p::v) J := by
  exact root_tie_read a b g (congrArg (read (p::v)) f) y t

end GraphCounts.BitLayer.OnePass.Cut
