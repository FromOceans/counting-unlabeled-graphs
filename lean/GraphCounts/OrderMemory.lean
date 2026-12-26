import GraphCounts.OrderReach

/-! The bound counts distinct stored keys, including the last stage
where only fixed points remain. It is independent of the modulus. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

def widthBound (n X : ℕ) :=
  (n+2)^(n/(X+1)) * (n+1)^(2*(bins X).card*(n+4).size+5)

variable {n : ℕ} {J P : List ℕ} {A : Finset OnePass.Key}

theorem realize_stage (e : OnePass.order n = P ++ J)
    (h : ∀ q ∈ A, Reach n q) (u : ∀ q ∈ A, q.1 = J) :
    ∃ S : Finset (List ℕ), (∀ L ∈ S, L.sum ≤ n) ∧ (∀ L ∈ S, ∀ i ∈ L, i ∈ P) ∧
      A.card ≤ (S.image (state n J)).card := by
  have existsL (q : ↥A) : ∃ L : List ℕ, L.sum ≤ n ∧ (∀ i ∈ L, i ∈ P) ∧
      q.val.2 = state n J L := by
    obtain ⟨_,D,L,b,s,a,c⟩ := h q.val q.property
    rw [u _ q.property] at b c
    have eq := List.append_cancel_right (e.symm.trans b)
    exact ⟨L,s,eq.symm ▸ a,c⟩
  choose f hf using existsL
  refine ⟨A.attach.image f,?_,?_,?_⟩
  · intro L hL
    obtain ⟨q,_,rfl⟩ := mem_image.mp hL
    exact (hf q).1
  · intro L hL
    obtain ⟨q,_,rfl⟩ := mem_image.mp hL
    exact (hf q).2.1
  · apply card_le_card_of_injOn Prod.snd
    · intro q hq
      let x : ↥A := ⟨q,hq⟩
      exact mem_image.mpr ⟨f x,mem_image_of_mem f (mem_attach A x),(hf x).2.2.symm⟩
    · intro q hq r hr v
      exact Prod.ext ((u q hq).trans (u r hr).symm) v

theorem last_stage (h : ∀ q ∈ A, Reach n q) (u : ∀ q ∈ A, q.1 = [1]) :
    A.card ≤ (n+1)^2 := by
  obtain ⟨S,s,a,l⟩ := realize_stage (P := BulkDP.order n) rfl h u
  apply (l.trans (state_card _ _ _)).trans
  rw [sq]
  apply Nat.mul_le_mul_left
  have v : S.image (vector [1]) ⊆ (range (n+1)).image (fun k => [k]) := by
    intro x hx
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hx
    have t : ∀ i ∈ L, 0 < i := by
      intro i hi
      have := (BulkDP.order_menu n).lower i (a L hL i hi)
      omega
    have b := (F_bounds 1 L (by decide) t).2.trans (s L hL)
    exact mem_image.mpr ⟨F 1 L,mem_range.mpr (by omega),rfl⟩
  exact (card_le_card v).trans (card_image_le.trans_eq (card_range _))

def StageLimit (n W : ℕ) :=
  ∀ {t : ℕ} {P Q : List ℕ} (S : Finset (List ℕ)), BulkDP.order n = P ++ t::Q →
    (∀ L ∈ S, L.sum ≤ n) → (∀ L ∈ S, ∀ i ∈ L, i ∈ P) →
    (S.image (state n ((t::Q) ++ [1]))).card ≤ W

theorem stages_bound_of {W : ℕ} (lim : StageLimit n W) (T P : List ℕ) (e : BulkDP.order n = P ++ T)
    (h : ∀ q ∈ A, Reach n q) (u : ∀ q ∈ A, q.1 <:+ T ++ [1]) :
    A.card ≤ T.length * W + (n+1)^2 := by
  induction T generalizing P A with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add]
    apply last_stage h
    intro q hq
    rcases List.suffix_cons_iff.mp (u _ hq) with v|v
    · exact v
    · exact ((h q hq).1 (by simpa using v)).elim
  | cons t T ih =>
    let J := (t::T) ++ [1]
    let p := fun q : OnePass.Key => q.1 = J
    have left : (A.filter p).card ≤ W := by
      have eq : OnePass.order n = P ++ J := by simp [OnePass.order,e,J]
      obtain ⟨S,s,a,l⟩ := realize_stage eq
        (A := A.filter p) (fun q hq => h q (mem_filter.mp hq).1)
        (fun _ hq => (mem_filter.mp hq).2)
      exact l.trans (lim S e s a)
    have right : (A.filter (fun q => ¬p q)).card ≤ T.length * W + (n+1)^2 := by
      apply ih (P++[t]) (by simpa using e) (fun q hq => h q (mem_filter.mp hq).1)
      intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp hq
      exact (List.suffix_cons_iff.mp (u q ha)).resolve_left hb
    rw [← filter_card_add_filter_neg_card_eq_card p,List.length_cons,Nat.succ_mul]
    omega

theorem cache_size_of (n m W : ℕ) (lim : StageLimit n W) :
    (evaluate n m).2.size ≤ (n+3)*W + (n+1)^2 := by
  let M := (evaluate n m).2
  have h : ∀ q ∈ M.keys.toFinset, Reach n q :=
    fun q hq => evaluate_legal n m q (Std.HashMap.mem_keys.mp (List.mem_toFinset.mp hq))
  have a : ∀ q ∈ M.keys.toFinset, q.1 <:+ BulkDP.order n ++ [1] := by
    intro q hq
    obtain ⟨_,P,_,e,_⟩ := h q hq
    exact ⟨P,e.symm⟩
  have z := stages_bound_of lim (BulkDP.order n) [] rfl h a
  have p : (BulkDP.order n).Perm (List.range' 2 (n+3)) := List.mergeSort_perm _ _
  rw [List.toFinset_card_of_nodup Std.HashMap.nodup_keys,Std.HashMap.length_keys,
    p.length_eq,List.length_range'] at z
  exact z

theorem stages_bound (X : ℕ) (T P : List ℕ) (e : BulkDP.order n = P ++ T)
    (h : ∀ q ∈ A, Reach n q) (u : ∀ q ∈ A, q.1 <:+ T ++ [1]) :
    A.card ≤ T.length * widthBound n X + (n+1)^2 := by
  apply stages_bound_of _ T P e h u
  exact fun S r s a => states_bound X S r s a

theorem cache_size (n m X : ℕ) :
    (evaluate n m).2.size ≤ (n+3)*widthBound n X + (n+1)^2 := by
  apply cache_size_of
  exact fun S r s a => states_bound X S r s a

end GraphCounts.BitLayer.OnePass.Cut
