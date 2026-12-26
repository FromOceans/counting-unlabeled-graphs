import GraphCounts.OrderClosure
import GraphCounts.OrderReach

/-! Every legal history gives a key in the final cache, even when
the traversal returned early at an intermediate cache hit. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Decode

theorem state_perm {L R : List ℕ} (n : ℕ) (J : List ℕ) (h : L.Perm R) :
    state n J L = state n J R := by
  have e : vector J L = vector J R :=
    List.map_congr_left fun x _ => (h.map (Nat.gcd x)).sum_eq
  rw [state,state,h.sum_eq,e]

theorem all_keys (n m : ℕ) (P J L : List ℕ) (e : OnePass.order n = P ++ J)
    (a : ∀ x ∈ L, x ∈ P) (s : L.sum ≤ n) (j : J ≠ []) :
    (J,state n J L) ∈ (evaluate n m).2 := by
  induction P using List.reverseRecOn generalizing J L with
  | nil =>
    have u : L = [] := by
      cases L with
      | nil => rfl
      | cons i I => exact (List.not_mem_nil (a i List.mem_cons_self)).elim
    rw [List.nil_append] at e
    subst J L
    have v : trim n (OnePass.order n) (vector (OnePass.order n) []) =
        (OnePass.order n).map (fun _ => 0) := by
      rw [vector,trim_map]
      apply List.map_congr_left
      simp [clip,F]
    simp only [state,List.sum_nil,Nat.sub_zero,v]
    exact (evaluate_closed n m).2 j
  | append_singleton P i ih =>
    let R := L.filter fun x => !(x == i)
    let r := L.count i
    have h : (List.replicate r i ++ R).Perm L := by
      unfold r R
      rw [← List.filter_beq]
      exact List.filter_append_perm _ _
    have d : r*i + R.sum = L.sum := by
      simpa only [List.sum_append,List.sum_replicate_nat] using h.sum_eq
    have u : ∀ x ∈ R, x ∈ P := by
      intro x hx
      obtain ⟨z,t⟩ := List.mem_filter.mp hx
      have k := a x z
      simp at t k
      exact k.resolve_right t
    have b : OnePass.order n = P ++ i::J := by simpa using e
    have c := ih (i::J) R b u (by omega) (List.cons_ne_nil _ _)
    have ip : 0 < i := by
      have k : i ∈ OnePass.order n := by rw [b]; simp
      rcases List.mem_append.mp k with z|z
      · have := (BulkDP.order_menu n).lower _ z
        omega
      · simp at z; omega
    have v : r ≤ (n-R.sum)/i := (Nat.le_div_iff_mul_le ip).mpr (by omega)
    have t := (evaluate_closed n m).1 i J (n-R.sum) (trim (n-R.sum) (i::J)
      (vector (i::J) R)) c r v j
    have y : n-R.sum-i*r = n-(List.replicate r i ++ R).sum := by
      rw [h.sum_eq,Nat.mul_comm i r]
      omega
    rw [step_trim,y] at t
    rw [← state_perm n J h]
    exact t

theorem cache_iff (n m : ℕ) (q : OnePass.Key) :
    q ∈ (evaluate n m).2 ↔ Reach n q := by
  refine ⟨evaluate_legal n m q,?_⟩
  rcases q with ⟨J,z⟩
  rintro ⟨j,P,L,e,b,a,d⟩
  change z = state n J L at d
  subst z
  exact all_keys n m P J L e a b j

theorem keys_independent (n m r : ℕ) :
    (evaluate n m).2.keys.toFinset = (evaluate n r).2.keys.toFinset := by
  ext q
  simp [Std.HashMap.mem_keys,cache_iff]

end GraphCounts.BitLayer.OnePass.Cut
