import GraphCounts.AddressTrace

/-! Cache the shifted targets eagerly, using only the remaining coordinates.
A read outside the list returns zero and is never required by the proof. -/
namespace GraphCounts.Arithmetic
open Mark.Joint

def markCache (d c C : ℕ) (f : ℕ → ℕ) (L : List ℕ) :=
  L.map (fun e => (e,updateMark d c C e (f e)))

def markRead : List (ℕ × Scalar) → ℕ → ℕ
  | [],_ => 0
  | (e,x)::l,j => if e = j then x.val else markRead l j

def markFee (l : List (ℕ × Scalar)) := (l.map fun x => cost x.2.log).sum

theorem markRead_eq {d c C j : ℕ} {f : ℕ → ℕ} {L : List ℕ} (h : j ∈ L) :
    markRead (markCache d c C f L) j = shift d c C f j := by
  induction L with
  | nil => simp at h
  | cons e L ih =>
    by_cases p : e = j
    · subst e
      simp [markCache,markRead,updateMark_val]
    · simp only [markCache,List.map_cons,markRead,if_neg p]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm p))

theorem markFee_bound {d c C r : ℕ} {f : ℕ → ℕ} {L : List ℕ}
    (hd : d ≤ r) (hc : c ≤ r) (hC : C ≤ r) (h : ∀ e ∈ L, e ≤ r ∧ f e ≤ e*c) :
    markFee (markCache d c C f L) ≤ L.length*updateCap r := by
  induction L with
  | nil => simp [markFee,markCache]
  | cons e L ih =>
    obtain ⟨⟨he,hf⟩,t⟩ := List.forall_mem_cons.mp h
    have g := updateMark_bound hd hc hC he (hf.trans (Nat.mul_le_mul he hc))
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add g (ih t)

theorem cache_valid {d n c : ℕ} {L : List ℕ} {m f o : ℕ → ℕ}
    (ok : Call.Valid o ⟨d::L,n,c,m,f⟩) (i : Fin ((Mark.Plan.make n c d).B+1)) :
    let p := Mark.Plan.make n c d
    Call.Valid o ⟨L,p.N i,p.C i,m,markRead (markCache d c (p.C i) f L)⟩ := by
  have a := ok.child_valid i
  refine ⟨a.cycles,a.nodup,?_,a.correct⟩
  intro e he
  dsimp only
  rw [markRead_eq he]
  exact a.valid e he

end GraphCounts.Arithmetic
