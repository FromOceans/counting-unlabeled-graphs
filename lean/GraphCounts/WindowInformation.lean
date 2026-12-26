import GraphCounts.PascalParity

/-! The independent-column model retains two constraints per column,
a magnitude bound and a known zero suffix. It does not require the
columns to arise from any permutation action. -/
namespace GraphCounts.BitLayer.Triangle
open Finset Taper

def top (d i : ℕ) := beginAt d (i+1)
def width (d i : ℕ) := top d i - zeros d i
def bits (d : ℕ) := ∑ i ∈ range d, width d i
def total (m : ℕ) := ∑ d ∈ range m, bits d

def Fits (d : ℕ) (v : ℕ → ℕ) :=
  ∀ i < d, 2^zeros d i ∣ v i ∧ v i < 2^top d i

theorem fits_graph (d : ℕ) : Fits d (fun i => Short.reduced d (col d i)) := by
  intro i hi
  have e := value_dvd d i
  rw [Taper.value,pow_add] at e
  have v := Taper.value_bound hi
  rw [Taper.value,finish,add_comm _ (pad d),pow_add] at v
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) e,Nat.lt_of_mul_lt_mul_left v⟩

theorem zeros_top {d i : ℕ} (a : i < d) : zeros d i ≤ top d i := by
  rw [top,beginAt,if_neg (Nat.succ_ne_zero _)]
  exact (zeros_le a).trans (Nat.le_add_left _ _)

abbrev Row (d : ℕ) := (i : Fin d) → Fin (2^width d i.val)
abbrev Family (m : ℕ) := (d : Fin m) → Row d.val

def unpack {d : ℕ} (x : Row d) (i : ℕ) :=
  if h : i < d then 2^zeros d i * (x ⟨i,h⟩).val else 0

theorem fits_unpack {d : ℕ} (x : Row d) : Fits d (unpack x) := by
  intro i hi
  rw [unpack,dif_pos hi]
  refine ⟨dvd_mul_right _ _,?_⟩
  have u := Nat.mul_lt_mul_of_pos_left (x ⟨i,hi⟩).isLt (Nat.two_pow_pos (zeros d i))
  simpa only [width,← pow_add,Nat.add_sub_of_le (zeros_top hi)] using u

theorem unpack_inj {d : ℕ} {x y : Row d} (e : ∀ i < d, unpack x i = unpack y i) : x = y := by
  funext i
  have u := e i i.isLt
  rw [unpack,unpack,dif_pos i.isLt,dif_pos i.isLt] at u
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) u)

theorem row_card (d : ℕ) : Fintype.card (Row d) = 2^bits d := by
  unfold Row
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (width d)]
  rfl

theorem family_card (m : ℕ) : Fintype.card (Family m) = 2^total m := by
  unfold Family
  rw [Fintype.card_pi]
  simp only [row_card]
  rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range bits]
  rfl

/-- Any exact protocol recovering every allowed table has injective
padded transcripts. This also applies to adaptive binary questions. -/
theorem lower {m q : ℕ} (answers : Family m → Fin q → Bool)
    (inj : Function.Injective answers) : total m ≤ q := by
  have v := Fintype.card_le_of_injective answers inj
  rw [family_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at v
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v

theorem overhead (d : ℕ) :
    bits d ≤ cost d ∧ cost d ≤ bits d + d*(d*pad d + slack d) := by
  have h (i : ℕ) (a : i < d) :
      width d i ≤ spent d i (i+1) ∧
      spent d i (i+1) ≤ width d i + (d*pad d + slack d) := by
    obtain ⟨u,v⟩ := spending d i (i+1) le_rfl
    have := Nat.mul_le_mul_right (pad d) (show i+1 ≤ d from a)
    unfold width top
    omega
  rw [by_column,bits]
  refine ⟨sum_le_sum (fun i hi => (h i (mem_range.mp hi)).1),?_⟩
  have g := sum_le_sum (s := range d) (fun i hi => (h i (mem_range.mp hi)).2)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at g
  exact g

end GraphCounts.BitLayer.Triangle
