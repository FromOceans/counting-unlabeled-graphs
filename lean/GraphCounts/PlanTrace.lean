import GraphCounts.ShiftTrace

/-! Arithmetic for a sample location, including the entire construction of
the interpolation window. Repeated subexpressions may be recomputed. -/
namespace GraphCounts.Arithmetic
open Scalar Mark.Joint

def origin (n c d : ℕ) : Scalar :=
  let H := bin .mul (lit d) (lit c)
  let δ := bin .add (lit n) H
  let B := bin .mul (lit 32) (bin .add (bin .add H δ) (lit 1))
  let S := bin .add (bin .mul (lit d) B) δ
  let v := bin .add (bin .add (bin .add S B) (lit d)) δ
  let t := bin .mul (lit 32) (bin .add (bin .add v (lit c)) (lit 1))
  let u := bin .add t (lit 1)
  bin .mul (lit 64) (bin .mul u u)

def pointC (n c d j : ℕ) := bin .add (origin n c d) (lit j)

def pointN (n c d j : ℕ) :=
  bin .add (lit n) (bin .mul (lit d) (bin .sub (pointC n c d j) (lit c)))

theorem origin_val (n c d : ℕ) : (origin n c d).val = (Mark.Plan.make n c d).x := by
  simp only [origin,bin,lit,Event.out,Op.eval,Mark.Plan.make,pow_two]

theorem pointC_val (n c d j : ℕ) :
    (pointC n c d j).val = (Mark.Plan.make n c d).C j := by
  exact congrArg (· + j) (origin_val n c d)

theorem pointN_val (n c d j : ℕ) :
    (pointN n c d j).val = (Mark.Plan.make n c d).N j := by
  exact congrArg (fun x => n+d*(x-c)) (pointC_val n c d j)

theorem fixedTiny {ι : Type} {R : ι → ℕ} (a : ℕ) : Tiny R (fun _ => lit a) :=
  ⟨constant a,_,.const a,fun _ => le_rfl⟩

theorem pointN_bound :
    ∃ P, NatPolynomial P ∧ ∀ {r n c d j : ℕ}, n ≤ r → c ≤ r → d ≤ r → j ≤ r →
      cost (pointN n c d j).log ≤ P r := by
  let I := Σ r : ℕ, Fin (r+1) × Fin (r+1) × Fin (r+1) × Fin (r+1)
  let R : I → ℕ := Sigma.fst
  have a := tiny (R := R) (v := fun i => i.2.1.val) fun i => Nat.le_of_lt_succ i.2.1.isLt
  have b := tiny (R := R) (v := fun i => i.2.2.1.val) fun i => Nat.le_of_lt_succ i.2.2.1.isLt
  have e := tiny (R := R) (v := fun i => i.2.2.2.1.val) fun i => Nat.le_of_lt_succ i.2.2.2.1.isLt
  have k := tiny (R := R) (v := fun i => i.2.2.2.2.val) fun i => Nat.le_of_lt_succ i.2.2.2.2.isLt
  have H := e.mul b
  have δ := a.add H
  have B := (fixedTiny 32).mul ((H.add δ).add (fixedTiny 1))
  have S := (e.mul B).add δ
  have v := ((S.add B).add e).add δ
  have u := ((fixedTiny 32).mul ((v.add b).add (fixedTiny 1))).add (fixedTiny 1)
  have C := ((fixedTiny 64).mul (u.mul u)).add k
  obtain ⟨P,hP,g⟩ := (a.add (e.mul (C.sub b))).ctrl
  refine ⟨P,hP,?_⟩
  intro r n c d j hn hc hd hj
  exact (g ⟨r,⟨n,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩,⟨j,by omega⟩⟩).2

end GraphCounts.Arithmetic
