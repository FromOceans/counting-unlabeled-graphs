import GraphCounts.PrimeLower

/-! Discard every tail factor larger than the leading prime of the
boundary. The projected products form one smooth partition. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def project (p : ℕ) : Word → ℕ
  | [] => 1
  | x::w => if x ≤ p then (x::w).prod else project p w

def projected (p : ℕ) (H : History) : Histogram :=
  H.map fun w => project p w.tail

def level (q : Word) := max 1 (q.headD 0)

variable {p X n : ℕ} {v w q : Word} {H : History}

theorem project_gcd (h : Valid w) (g : Valid v) (a : v.headD 0 ≤ p) :
    Nat.gcd (project p w) v.prod = Nat.gcd w.prod v.prod := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [project]
    split
    · rfl
    · next b => rw [delete_prime h g (a.trans_lt (lt_of_not_ge b)),ih (tail_valid h)]

theorem project_smooth (p : ℕ) (h : Valid w) :
    0 < project p w ∧ (word (project p w)).headD 0 < p+1 ∧ project p w ≤ w.prod := by
  induction w with
  | nil => simp [project,word]
  | cons x w ih =>
    rw [project]
    split
    · next b =>
      have t := List.prod_pos (fun y hy => (h.1 y hy).pos)
      refine ⟨t,?_,le_rfl⟩
      have d := word_valid (x::w).prod
      have e := word_prod t
      generalize word (x::w).prod = u at d e ⊢
      cases u with
      | nil => simp
      | cons y u =>
        have r : y ∣ (x::w).prod := e ▸ (show y ∣ (y::u).prod from dvd_mul_right _ _)
        have z := prime_factor h (head_prime d) r
        apply Nat.lt_succ_of_le
        rcases List.mem_cons.mp z with rfl|z
        · exact b
        · exact ((List.pairwise_cons.mp h.2).1 _ z).trans b
    · obtain ⟨a,b,c⟩ := ih (tail_valid h)
      exact ⟨a,b,c.trans (Nat.le_mul_of_pos_left _ (head_prime h).pos)⟩

theorem project_read (h : left q H) (g : Valid v) (l : v ≤ q) :
    read v (projected (level q) H) = read v (tails H) := by
  simp only [projected,read,tails,Multiset.map_coe,Multiset.sum_coe,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  obtain ⟨a,b⟩ := h w hw
  cases w with
  | nil => cases List.lex_lt.mpr b
  | cons x w => exact project_gcd (tail_valid a) g ((head_le l).trans (le_max_right _ _))

theorem level_pos (q : Word) : 0 < level q := le_max_left 1 (q.headD 0)

theorem project_weight (h : left q H) :
    level q * (projected (level q) H).sum ≤ (H.map List.prod).sum := by
  induction H with
  | nil => simp [projected]
  | cons w H ih =>
    obtain ⟨⟨a,b⟩,c⟩ := List.forall_mem_cons.mp h
    cases w with
    | nil => cases List.lex_lt.mpr b
    | cons x w =>
      have l : level q ≤ x := max_le (head_prime a).pos (head_le b.le)
      have r := Nat.mul_le_mul l (project_smooth (level q) (tail_valid a)).2.2
      have k := ih c
      simp only [projected,Multiset.sum_coe,List.map_cons,List.tail_cons,List.sum_cons,
        List.prod_cons,mul_add] at k ⊢
      exact Nat.add_le_add r k

theorem project_member (h : left q H) (z : (H.map List.prod).sum ≤ n) :
    projected (level q) H ∈ smoothBags n (level q+1) (level q) := by
  refine (smooth_mem (level_pos q)).mpr ⟨(project_weight h).trans z,?_⟩
  intro i hi
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
  obtain ⟨u,b⟩ := h w hw
  cases w with
  | nil => cases List.lex_lt.mpr b
  | cons x w =>
    have r := project_smooth (level q) (tail_valid u)
    exact ⟨r.1,r.2.1⟩

theorem small_weight {L : List ℕ} (a : Past n q L) (X : ℕ) :
    (((small X L).map word).map List.prod).sum ≤ n := by
  have e : ((small X L).map word).map List.prod = small X L := by
    rw [List.map_map]
    exact List.map_congr_left (g := id)
      (fun i hi => word_prod (a.valid i (List.mem_filter.mp hi).1).1) |>.trans (List.map_id _)
  rw [e]
  exact (List.filter_sublist.sum_le_sum (fun _ _ => Nat.zero_le _)).trans a.size

end GraphCounts.BitLayer.OnePass.Cut
