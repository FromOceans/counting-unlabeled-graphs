import GraphCounts.DotCost

/-! Charge every difference and cached reconstruction row, with the
factorial traces of the binomial coefficients included. -/
namespace GraphCounts.Arithmetic
open Finset Mark.Joint
variable {x D B r : ℕ} {f : ℕ → ℕ}

def differences (f : ℕ → ℕ) (D : ℕ) :=
  (List.range D).map (fun j => (⟨.sub,f (j+1),f j⟩ : Event))

theorem differences_fit (h : Newton.bounded (D+1) B f) :
    Fits B (differences f (D+1)) := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hj
  exact ⟨h _ (by omega),h _ (by omega)⟩

def reconstruct (x : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ) × List Event
  | 0, g => (fun _ => g 0,[])
  | d+1, g =>
    let lower := reconstruct x d (cacheRow (d+1) (delta g))
    let row := cacheRow (d+1) lower.1
    let a := dot x Nat.succ row (d+1)
    let sub : Event := ⟨.sub,g 0,a.1⟩
    (fun | 0 => sub.out | j+1 => row j,
      sub::(a.2 ++ lower.2 ++ differences g (d+1)))

theorem reconstruct_eq (x D : ℕ) (f : ℕ → ℕ) :
    (reconstruct x D f).1 = interpolate x D f := by
  induction D generalizing f with
  | zero => rfl
  | succ d ih =>
    funext i
    cases i <;> simp only [reconstruct,interpolate,ih,Event.out,Op.eval,dot_out]

def rowLength (r : ℕ) := 1+(r+1)*(2*r+5)+(r+1)
theorem rowLength_poly : NatPolynomial rowLength := by
  have v := NatPolynomial.var
  have a := v.add (.const 1)
  exact ((NatPolynomial.const 1).add
    (a.mul (((NatPolynomial.const 2).mul v).add (.const 5)))).add a

theorem reconstruct_length (hx : x ≤ r) (hd : D ≤ r) (f : ℕ → ℕ) :
    (reconstruct x D f).2.length ≤ D * rowLength r := by
  induction D generalizing f with
  | zero => simp [reconstruct]
  | succ d ih =>
    let g := cacheRow (d+1) (delta f)
    let row := cacheRow (d+1) (reconstruct x d g).1
    have a := ih (by omega) g
    have b := (dot_length x Nat.succ row (d+1)).trans
      (Nat.mul_le_mul (show d+1 ≤ r+1 by omega) (show 2*x+5 ≤ 2*r+5 by omega))
    rw [Nat.succ_mul d]
    change ((dot x Nat.succ row (d+1)).2 ++ (reconstruct x d g).2 ++ differences f (d+1)).length
      + 1 ≤ d * rowLength r + rowLength r
    simp only [List.length_append,differences,List.length_map,List.length_range]
    unfold rowLength at *
    omega

theorem reconstruct_fits (h : Newton.bounded D B f) (hx : x ≤ r) (hd : D ≤ r) (hb : B ≤ r) :
    Fits (dotWidth r r r) (reconstruct x D f).2 := by
  induction D generalizing f with
  | zero => simp [reconstruct,Fits]
  | succ d ih =>
    let g := cacheRow (d+1) (delta f)
    let row := cacheRow (d+1) (reconstruct x d g).1
    have hg : Newton.bounded d B g := Newton.differences h
    have hr : Newton.bounded d B row := by
      intro j hj
      unfold row
      rw [cacheRow_eq _ (by omega),reconstruct_eq]
      exact Newton.coefficients hg j hj
    have a := ih hg (by omega)
    have b := (dot_fits (x := x) hr Nat.succ le_rfl).mono
      (dot_width_le hx (by omega : d ≤ r) hb)
    have le : B ≤ dotWidth r r r := by unfold dotWidth; omega
    have c := (differences_fit h).mono le
    have rest := (fits_append _ _ _).mpr ⟨(fits_append _ _ _).mpr ⟨b,a⟩,c⟩
    have val : (dot x Nat.succ row (d+1)).1 ≤ 2^(dotWidth r r r) := by
      rw [dot_out]
      have z := Nat.mul_le_mul hx hx
      exact (Newton.sum_bound hr Nat.succ _ Subset.rfl).trans
        (Nat.pow_le_pow_right (by decide) (by unfold dotWidth; omega))
    rw [reconstruct]
    simp only [Fits,List.forall_mem_cons]
    exact ⟨⟨(h 0 (Nat.zero_le _)).trans (Nat.pow_le_pow_right (by decide) le),val⟩,rest⟩

def newtonBudget (r : ℕ) := r * rowLength r * charge (dotWidth r r r)

theorem newton_poly : NatPolynomial newtonBudget :=
  (NatPolynomial.var.mul rowLength_poly).mul (charge_poly.comp dotWidth_poly)

theorem newton_cost (h : Newton.bounded D B f) (hx : x ≤ r) (hd : D ≤ r) (hb : B ≤ r) :
    cost (reconstruct x D f).2 ≤ newtonBudget r :=
  (cost_le (reconstruct_fits h hx hd hb)).trans (Nat.mul_le_mul_right _
    ((reconstruct_length hx hd f).trans (Nat.mul_le_mul_right _ hd)))

end GraphCounts.Arithmetic
