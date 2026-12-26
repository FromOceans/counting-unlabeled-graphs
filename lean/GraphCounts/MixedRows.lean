import GraphCounts.Tiling

/-! The staggered decoder remains injective for arbitrary placements
of whole rows. Paired boundary rows use their prescribed residues. -/
namespace GraphCounts.BitLayer.Compact
open Taper Factored Triangle
namespace Block
variable (R : Block)

def Allowed (D : ℕ → ℕ) :=
  (∀ j < R.v-R.u, 2*R.d ≤ D j) ∧
  ∀ j < R.v-R.u, j < pad R.d → ∃ p, 2*R.d ≤ p*stride R.d ∧ D j = lane R.d R.t p

def loc (D : ℕ → ℕ) (i h : ℕ) := D (R.slot i h)+(i-R.t)
def alt (i h N : ℕ) :=
  if R.u+pad R.d ≤ R.v ∧ R.skew i h < R.v then R.skew i h + shift N (col R.d R.t)
  else h+pad R.d

def Seen (D x y : ℕ → ℕ) :=
  ∀ i h, R.covers i h → Same R.d (R.loc D i h) (R.alt i h (R.loc D i h)) x y

variable {x y D : ℕ → ℕ}

theorem open_mixed (cert : R.Allowed D) (a : R.u+pad R.d ≤ R.v)
    (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) (o : R.Seen D x y) :
    Low R.d R.t (R.u+pad R.d) x y := by
  suffices ∀ r ≤ pad R.d, Low R.d R.t (R.u+r) x y from this _ le_rfl
  intro r
  induction r with
  | zero => exact fun _ => R.enter q f
  | succ r ih =>
    intro b
    have z := R.quiet (by omega : R.u+r < R.v) q
    rw [← add_assoc]
    obtain ⟨page,w,eq⟩ := cert.2 r (by omega) b
    apply staggered (p := page) R.pos R.fit w (ih (by omega)) z.1 z.2
    intro j hj
    let i := R.t+j
    have k : i < R.d := by have := R.fit; unfold i; omega
    have g := R.adj_le (i := i) (by unfold i; omega) k
    by_cases e : R.u+r+R.adj i < R.u+pad R.d
    · right
      exact bit_eq (f i k) e
    left
    let h := R.u+r+R.adj i-pad R.d
    have c : R.covers i h := by unfold covers i h; omega
    have m : R.skew i h = R.u+r := by unfold skew h; omega
    have y₁ : R.loc D i h = lane R.d i page := by
      rw [loc,slot,if_neg (by omega),m,if_pos (by omega),Nat.add_sub_cancel_left,eq]
      unfold lane col i
      omega
    have l := o i h c
    rw [alt,if_pos ⟨a,by omega⟩,m,y₁] at l
    exact l

theorem mid_mixed (cert : R.Allowed D) (a : R.u+pad R.d ≤ R.v)
    (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) (o : R.Seen D x y) :
    Low R.d R.t R.v x y := by
  suffices ∀ z, R.u+pad R.d ≤ z → z ≤ R.v → Low R.d R.t z x y from this _ a le_rfl
  intro z l
  induction z, l using Nat.le_induction with
  | base => exact fun _ => R.open_mixed cert a q f o
  | succ z l ih =>
    intro b
    have v := R.quiet (by omega : z < R.v) q
    have c : 2*R.d ≤ D (z-R.u) := cert.1 _ (by omega)
    apply consecutive R.pos R.fit c (ih (by omega)) v.1 v.2
    intro j hj
    let i := R.t+j
    have k : i < R.d := by have := R.fit; unfold i; omega
    have g := R.adj_le (i := i) (by unfold i; omega) k
    let h := z+R.adj i-pad R.d
    have m : R.skew i h = z := by unfold skew h; omega
    have n : R.loc D i h = D (z-R.u)+j := by
      rw [loc,slot,if_neg (by omega),m,if_pos (by omega)]
      simp [i]
    have s := o i h (by unfold covers i h; omega)
    rw [alt,if_pos ⟨a,by omega⟩,m,n] at s
    exact s

/-- Once the bulk has been decoded, spend only the complementary
digits on the upper boundary. Short runs use plain triangular rows. -/
theorem recover_mixed (cert : R.Allowed D) (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) (o : R.Seen D x y) :
    Flat R.d (R.v+pad R.d) x y := by
  let z := max (R.u+pad R.d) R.v
  have init : Flat R.d z x y := by
    by_cases a : R.u+pad R.d ≤ R.v
    · rw [show z = R.v from max_eq_right a]
      intro i hi
      by_cases b : i < R.t
      · rw [q.left _ b]
      have e := R.mid_mixed cert a q f o i hi
      rw [residue,residue,if_neg b,if_neg b] at e
      exact (show x i ≡ y i [MOD 2^prec R.d R.t R.v i] from e).of_dvd
        (Nat.pow_dvd_pow _ (Nat.le_add_right _ _))
    · rw [show z = R.u+pad R.d from max_eq_left (by omega)]
      exact f
  have u := R.rise
  suffices ∀ h, z ≤ h → h ≤ R.v+pad R.d → Flat R.d h x y from this _ (by unfold z; omega) le_rfl
  intro h l
  induction h, l using Nat.le_induction with
  | base => exact fun _ => init
  | succ h l ih =>
    intro b
    have a : R.u+pad R.d ≤ h := (le_max_left _ _).trans l
    have c : R.v ≤ h := (le_max_right _ _).trans l
    let idx := if R.v < R.u+pad R.d then h-pad R.d-R.u else R.v-1-(h-pad R.d)
    obtain ⟨page,_,eq⟩ := cert.2 idx (by unfold idx; split <;> omega) (by unfold idx; split <;> omega)
    apply plain (p := page) (ih (by omega))
    intro i hi
    by_cases g : i < R.t ∨ R.t+R.w ≤ i
    · exact Or.inr (R.outside q hi b g)
    have e := R.adj_le (i := i) (by omega) hi
    have m : R.skew i (h-pad R.d) = h-R.adj i := by unfold skew; omega
    have n := o i (h-pad R.d) (by unfold covers; omega)
    by_cases r : R.v < R.u+pad R.d
    · left
      have e₁ : R.loc D i (h-pad R.d) = lane R.d i page := by
        rw [loc,slot,if_pos r,show h-pad R.d-R.u = idx from (if_pos r).symm,eq]
        unfold lane col
        omega
      rw [alt,if_neg (by omega),e₁,Nat.sub_add_cancel (by omega)] at n
      exact n
    by_cases s : h-R.adj i < R.v
    · right
      have v := R.mid_mixed cert (by omega) q f o i hi
      rw [residue,residue,if_neg (by omega),if_neg (by omega)] at v
      exact bit_eq (show x i ≡ y i [MOD 2^(R.v+R.adj i)] from v) (by omega)
    left
    have e₁ : R.loc D i (h-pad R.d) = lane R.d i page := by
      rw [loc,slot,if_neg r,m,if_neg s,show R.v-1-(h-pad R.d) = idx from (if_neg r).symm,eq]
      unfold lane col
      omega
    rw [alt,if_neg (by omega),e₁,Nat.sub_add_cancel (by omega)] at n
    exact n

end Block
end GraphCounts.BitLayer.Compact
