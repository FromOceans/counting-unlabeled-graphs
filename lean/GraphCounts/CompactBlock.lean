import GraphCounts.BoundaryPlanes

/-! A rectangle of w columns and v-u bit planes. All coefficients are
scaled by 2^pad so that staggered positions are always nonnegative.
The same ticket (i,h) names the unscaled digit throughout. -/
namespace GraphCounts.BitLayer.Compact
open Taper Factored Triangle

structure Block where
  d : ℕ
  t : ℕ
  w : ℕ
  u : ℕ
  v : ℕ
  start : ℕ
  pos : 0 < w
  fit : t+w ≤ d
  rise : u < v
  large : 2*d ≤ start

namespace Block
variable (R : Block)

def covers (i h : ℕ) := R.t ≤ i ∧ i < R.t+R.w ∧ R.u ≤ h ∧ h < R.v
def adj (i : ℕ) := shift (col R.d i) (col R.d R.t)
def skew (i h : ℕ) := h + pad R.d - R.adj i
def count := R.w * (R.v-R.u)
def bulk := (R.v-(R.u+pad R.d))*R.w
def pg := (R.start+R.bulk)/stride R.d + 1
def stop := R.start + R.count + (2*pad R.d+2)*stride R.d
def origin (z : ℕ) := R.start + (z-(R.u+pad R.d))*R.w

def order (i h : ℕ) :=
  if R.v < R.u+pad R.d then lane R.d i (R.pg+(h-R.u))
  else if R.skew i h < R.u+pad R.d then lane R.d i (R.pg+(R.skew i h-R.u))
  else if R.skew i h < R.v then R.origin (R.skew i h)+(i-R.t)
  else lane R.d i (R.pg+pad R.d+(h+pad R.d-R.v))

def height (i h : ℕ) :=
  if R.u+pad R.d ≤ R.v ∧ R.skew i h < R.v then
    R.skew i h + shift (R.order i h) (col R.d R.t)
  else h+pad R.d

def observations (x y : ℕ → ℕ) :=
  ∀ i h, R.covers i h → Same R.d (R.order i h) (R.height i h) x y

structure Ends (x y : ℕ → ℕ) : Prop where
  left : ∀ i < R.t, x i = y i
  right : ∀ i, R.t+R.w ≤ i → i < R.d →
    2^(R.v+pad R.d) ∣ x i ∧ 2^(R.v+pad R.d) ∣ y i

theorem adj_le {i : ℕ} (a : R.t ≤ i) (b : i < R.d) : R.adj i ≤ pad R.d :=
  pad_shift (by unfold col; omega) (by unfold col; omega) (by unfold col; omega)

theorem pg_ge : 2*R.d ≤ R.pg*stride R.d := by
  have z := Nat.mod_lt (R.start+R.bulk) (show 0 < stride R.d from Nat.two_pow_pos _)
  have e := Nat.mod_add_div (R.start+R.bulk) (stride R.d)
  rw [pg,Nat.add_mul,one_mul,mul_comm _ (stride R.d)]
  have := R.large
  omega

variable {x y : ℕ → ℕ}

theorem quiet {z : ℕ} (b : z < R.v) (q : R.Ends x y) :
    Quiet R.d R.t R.w z x ∧ Quiet R.d R.t R.w z y := by
  have e (j : ℕ) (a : R.w ≤ j) (c : R.t+j < R.d) :
      digit R.d R.t z x j = 0 ∧ digit R.d R.t z y j = 0 := by
    have v := prec_le c (Nat.le_add_right R.t j) z
    have g := q.right (R.t+j) (by omega) c
    have u : prec R.d R.t z (R.t+j) < R.v+pad R.d := by omega
    unfold digit
    rw [← low_bit _ u,← low_bit (y _) u,Nat.mod_eq_zero_of_dvd g.1,Nat.mod_eq_zero_of_dvd g.2]
    simp [bit]
  exact ⟨fun j a c => (e j a c).1,fun j a c => (e j a c).2⟩

theorem enter (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) :
    Low R.d R.t R.u x y := by
  intro i hi
  by_cases a : i < R.t
  · simp only [residue,if_pos a,q.left i a]
  rw [residue,residue,if_neg a,if_neg a]
  exact (f i hi).of_dvd (Nat.pow_dvd_pow _ (prec_le hi (by omega) R.u))

theorem opening (a : R.u+pad R.d ≤ R.v)
    (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) (o : R.observations x y) :
    Low R.d R.t (R.u+pad R.d) x y := by
  suffices ∀ r ≤ pad R.d, Low R.d R.t (R.u+r) x y from this _ le_rfl
  intro r
  induction r with
  | zero => exact fun _ => R.enter q f
  | succ r ih =>
    intro b
    have z := R.quiet (by omega : R.u+r < R.v) q
    rw [← add_assoc]
    apply staggered (p := R.pg+r) R.pos R.fit
      (R.pg_ge.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) (ih (by omega)) z.1 z.2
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
    have y₁ : R.order i h = lane R.d i (R.pg+r) := by
      rw [order,if_neg (by omega),m,if_pos (by omega),Nat.add_sub_cancel_left]
    have l := o i h c
    rw [height,if_pos ⟨a,by omega⟩,m,y₁] at l
    exact l

theorem middle (a : R.u+pad R.d ≤ R.v)
    (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) (o : R.observations x y) :
    Low R.d R.t R.v x y := by
  suffices ∀ z, R.u+pad R.d ≤ z → z ≤ R.v → Low R.d R.t z x y from this _ a le_rfl
  intro z l
  induction z, l using Nat.le_induction with
  | base => exact fun _ => R.opening a q f o
  | succ z l ih =>
    intro b
    have v := R.quiet (by omega : z < R.v) q
    have c : 2*R.d ≤ R.origin z := R.large.trans (Nat.le_add_right _ _)
    apply consecutive R.pos R.fit c (ih (by omega)) v.1 v.2
    intro j hj
    let i := R.t+j
    have k : i < R.d := by have := R.fit; unfold i; omega
    have g := R.adj_le (i := i) (by unfold i; omega) k
    let h := z+R.adj i-pad R.d
    have m : R.skew i h = z := by unfold skew h; omega
    have n : R.order i h = R.origin z+j := by
      rw [order,if_neg (by omega),m,if_neg (by omega),if_pos (by omega)]
      simp [i]
    have s := o i h (by unfold covers i h; omega)
    rw [height,if_pos ⟨a,by omega⟩,m,n] at s
    exact s

theorem outside (q : R.Ends x y) {i h : ℕ} (hi : i < R.d)
    (g : h < R.v+pad R.d) (b : i < R.t ∨ R.t+R.w ≤ i) : bit (x i) h = bit (y i) h := by
  rcases b with a|a
  · rw [q.left i a]
  have u := q.right i a hi
  exact bit_eq (show x i ≡ y i [MOD 2^(R.v+pad R.d)] from
    (Nat.mod_eq_zero_of_dvd u.1).trans (Nat.mod_eq_zero_of_dvd u.2).symm) g

/-- Once the bulk has been decoded, spend only the complementary
digits on the upper boundary. Short runs use plain triangular rows. -/
theorem recover (q : R.Ends x y) (f : Flat R.d (R.u+pad R.d) x y) (o : R.observations x y) :
    Flat R.d (R.v+pad R.d) x y := by
  let z := max (R.u+pad R.d) R.v
  have init : Flat R.d z x y := by
    by_cases a : R.u+pad R.d ≤ R.v
    · rw [show z = R.v from max_eq_right a]
      intro i hi
      by_cases b : i < R.t
      · rw [q.left _ b]
      have e := R.middle a q f o i hi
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
    let page := if R.v < R.u+pad R.d then R.pg+(h-pad R.d-R.u) else R.pg+pad R.d+(h-R.v)
    apply plain (p := page) (ih (by omega))
    intro i hi
    by_cases g : i < R.t ∨ R.t+R.w ≤ i
    · exact Or.inr (R.outside q hi b g)
    have e := R.adj_le (i := i) (by omega) hi
    have m : R.skew i (h-pad R.d) = h-R.adj i := by unfold skew; omega
    have n := o i (h-pad R.d) (by unfold covers; omega)
    by_cases r : R.v < R.u+pad R.d
    · left
      rw [height,if_neg (by omega),order,if_pos r,Nat.sub_add_cancel (by omega)]
        at n
      simpa only [page,if_pos r] using n
    by_cases s : h-R.adj i < R.v
    · right
      have v := R.middle (by omega) q f o i hi
      rw [residue,residue,if_neg (by omega),if_neg (by omega)] at v
      exact bit_eq (show x i ≡ y i [MOD 2^(R.v+R.adj i)] from v) (by omega)
    left
    rw [height,if_neg (by omega),order,if_neg r,m,if_neg (by omega),if_neg s,
      Nat.sub_add_cancel (by omega)] at n
    simpa only [page,if_neg r] using n

end Block
end GraphCounts.BitLayer.Compact
