import GraphCounts.PairedEnds

/-! A list of boundary rows specifies (residue, width) pairs.
Between rows we may insert a multiset of freely positioned interior
rounds. The sum of their widths is charged to actual rounds, so no
unused position is inserted. -/
namespace GraphCounts.BitLayer.Compact
open Finset Triangle Taper

def mass (d : ℕ) (f : ℕ → ℕ) := ∑ w ∈ Icc 1 (d/10), f w
def span (d : ℕ) (f : ℕ → ℕ) := ∑ w ∈ Icc 1 (d/10), w*f w
def plenty (d : ℕ) (f : ℕ → ℕ) := ∀ w, f w ≤ d/2-pad d
def copies (i n w : ℕ) := if w = i then n else 0

theorem charge_copies {d i : ℕ} (p : 1 ≤ i) (b : i ≤ d/10) (n : ℕ) :
    mass d (copies i n) = n ∧ span d (copies i n) = i*n := by
  have t := mem_Icc.mpr ⟨p,b⟩
  simp [mass,span,copies,mul_ite,t]

theorem add_mass (d : ℕ) (f g : ℕ → ℕ) : mass d (f+g) = mass d f + mass d g := by
  simp [mass,sum_add_distrib]

theorem add_span (d : ℕ) (f g : ℕ → ℕ) : span d (f+g) = span d f + span d g := by
  simp [span,mul_add,sum_add_distrib]

theorem supply_step {d r : ℕ} {f : ℕ → ℕ} (a : 2^24 ≤ d)
    (b : mass d f ≤ 400*d*pad d) (c : plenty d f) (l : r < stride d) :
    ∃ g, mass d g = 200 ∧ span d g = r+stride d ∧ plenty d (f+g) := by
  obtain ⟨u,v⟩ := eventually_large a
  obtain ⟨i,j,k,m,n,hi,hj,hk,hm,p,q⟩ := fill_gap u v b l
  let g := copies i (100-n) + copies j (100-n) + (copies k n + copies m n)
  have e := charge_copies hi.1 hi.2.1 (100-n)
  have z := charge_copies hj.1 hj.2.1 (100-n)
  have w := charge_copies hk.1 hk.2.1 n
  have t := charge_copies hm.1 hm.2.1 n
  refine ⟨g,?_,?_,?_⟩
  · simp only [g,add_mass,e.1,z.1,w.1,t.1]
    omega
  · simp only [g,add_span,e.2,z.2,w.2,t.2]
    rw [← q]
    ring
  · intro x
    have r : g x ≤ 200 := by
      simp only [g,Pi.add_apply,copies]
      split_ifs <;> omega
    by_cases h : x = i ∨ x = j ∨ x = k ∨ x = m
    · have s : f x+200 ≤ d/2-pad d := by
        rcases h with rfl|rfl|rfl|rfl
        · exact hi.2.2
        · exact hj.2.2
        · exact hk.2.2
        · exact hm.2.2
      exact (Nat.add_le_add_left r _).trans s
    · push_neg at h
      simpa [g,copies,h.1,h.2.1,h.2.2.1,h.2.2.2] using c x

/-- The cursor always advances by exactly the number of assigned
orders. The last load vector certifies simultaneous availability. -/
inductive Packs (d : ℕ) : ℕ → List (ℕ × ℕ) → (ℕ → ℕ) → Prop
  | done (x f) : plenty d f → Packs d x [] f
  | step {x f r w jobs} (g : ℕ → ℕ) :
      (x+span d g) % stride d = r % stride d →
      Packs d (x+span d g+w) jobs (f+g) → Packs d x ((r,w)::jobs) f

theorem packing_aux {d : ℕ} (a : 2^24 ≤ d) (jobs : List (ℕ × ℕ))
    (x : ℕ) (f : ℕ → ℕ) (p : plenty d f)
    (c : mass d f + 200*jobs.length ≤ 400*d*pad d) : Packs d x jobs f := by
  induction jobs generalizing x f with
  | nil => exact .done x f p
  | cons rw₀ jobs ih =>
    obtain ⟨r,w⟩ := rw₀
    have v : 0 < stride d := Nat.two_pow_pos _
    have u := Nat.mod_lt x v
    obtain ⟨g,e,h,l⟩ := supply_step a (show mass d f ≤ 400*d*pad d by omega) p
      (Nat.mod_lt (r+stride d-x%stride d) v)
    apply Packs.step g
    · rw [h,← add_assoc,Nat.add_mod_right,Nat.add_mod x,Nat.mod_mod,Nat.add_mod_mod,Nat.add_sub_of_le
        (show x%stride d ≤ r+stride d by omega),Nat.add_mod_right]
    · apply ih _ _ l
      rw [add_mass,e]
      rw [List.length_cons] at c
      omega

theorem gap_free {d : ℕ} (a : 2^24 ≤ d) (jobs : List (ℕ × ℕ)) (x : ℕ)
    (b : jobs.length ≤ 2*d*pad d) : Packs d x jobs 0 := by
  apply packing_aux a jobs x 0 (fun _ => Nat.zero_le _)
  have e : mass d 0 = 0 := by simp [mass]
  rw [e]
  nlinarith only [b]

end GraphCounts.BitLayer.Compact
