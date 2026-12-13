import GraphCounts.NewtonCost

/-! Trace normalization of a graph-count sample. Even the shift exponents
are computed in the trace, rather than treated as free parameters. -/
namespace GraphCounts.Arithmetic
open Mark.Joint

def sampleTrace (n d v : ℕ) : ℕ × List Event :=
  if d = 0 then (v,[]) else
    let a := factorialTrace n
    let c := chooseTrace n 2
    let p : Event := ⟨.mul,n,d⟩
    let b : Event := ⟨.sub,c.1,p.out⟩
    let s := powerTrace 2 b.out
    let t := powerTrace 2 n
    let u : Event := ⟨.mul,a.1,v⟩
    let q : Event := ⟨.div,u.out,s.1⟩
    let z : Event := ⟨.mod,q.out,t.1⟩
    (z.out,z::q::u::b::p::(t.2 ++ s.2 ++ c.2 ++ a.2))

theorem sample_out (n d v : ℕ) :
    (sampleTrace n d v).1 =
      if d = 0 then v else (n.factorial*v / 2^cut n d) % 2^n := by
  unfold sampleTrace
  split <;> simp [Event.out,Op.eval,choose_out,factorial_out,power_out,cut]

def normalized (d : ℕ) (v : Fin (2*d+1) → ℕ) :=
  cacheRow (2*d+1) fun j => if h : j < 2*d+1 then
    (sampleTrace (start d+j) d (v ⟨j,h⟩)).1 else 0

theorem normalized_eq (d : ℕ) (v : Fin (2*d+1) → ℕ) :
    normalized d v = samples d v := by
  simp only [normalized,samples,sample_out]

variable {n d r : ℕ}

theorem two_power_fit (h : n ≤ r) : Fits r (powerTrace 2 n).2 := by
  have t := product_fits (n := n) (b := 1) (x := fun _ => 2) (fun _ _ => by norm_num)
  rw [one_mul] at t
  exact t.mono h

def sampleLength (r : ℕ) := r*r+4*r+8

theorem sample_length (hn : n ≤ r) (d v : ℕ) :
    (sampleTrace n d v).2.length ≤ sampleLength r := by
  unfold sampleTrace
  split
  · exact Nat.zero_le _
  · simp only [List.length_cons,List.length_append,Event.out,Op.eval,choose_out,fastChoose_eq,
      powerTrace,factorialTrace,product_length,sampleLength]
    have := choose_length n 2
    have := Mark.choose_bits hn
    omega

def boundWidth (r : ℕ) := 2*(r*r)+r+1

theorem sample_fits (hn : n ≤ r) (hd : d ≤ r) :
    Fits (boundWidth r) (sampleTrace n d (a n)).2 := by
  have h : n ≤ r*r := hn.trans (by nlinarith)
  have hc := Mark.choose_bits hn
  have he : cut n d ≤ r*r := (Nat.sub_le _ _).trans hc
  have le : r*r+r*r ≤ boundWidth r := by unfold boundWidth; omega
  have ll : r*r ≤ boundWidth r := by omega
  have aa := factorial_fits hn
  have bb := choose_fits hn 2
  have cc := two_power_fit he
  have dd := two_power_fit h
  have pp := Nat.pow_le_pow_right (by decide : 0 < 2) ll
  have ha := (count_upper n).trans (Nat.pow_le_pow_right (by decide) hc)
  have hf := Mark.fact_bits hn
  have prod := (Mark.mul_bits hf ha).trans (Nat.pow_le_pow_right (by decide) le)
  have tiny : r*r ≤ 2^(boundWidth r) := Nat.lt_two_pow_self.le.trans pp
  have nd := (Nat.mul_le_mul hn hd).trans tiny
  have cutpow := Nat.pow_le_pow_right (by decide : 0 < 2) (he.trans ll)
  have npow := Nat.pow_le_pow_right (by decide : 0 < 2) (h.trans ll)
  unfold sampleTrace
  split
  · simp [Fits]
  · have rest := (fits_append _ _ _).mpr ⟨(fits_append _ _ _).mpr
      ⟨(fits_append _ _ _).mpr ⟨dd.mono ll,cc.mono ll⟩,bb.mono le⟩,aa.mono ll⟩
    simp only [Fits,List.forall_mem_cons,Event.out,Op.eval,choose_out,fastChoose_eq,
      factorial_out,power_out]
    exact ⟨⟨(Nat.div_le_self _ _).trans prod,npow⟩,⟨prod,cutpow⟩,
      ⟨hf.trans pp,ha.trans pp⟩,⟨hc.trans tiny,nd⟩,⟨h.trans tiny,(hd.trans (by nlinarith :
        r ≤ r*r)).trans tiny⟩,rest⟩

def sampleBudget (r : ℕ) := sampleLength r * charge (boundWidth r)

theorem sample_poly : NatPolynomial sampleBudget := by
  have v := NatPolynomial.var
  have s := v.mul v
  have l := (s.add ((NatPolynomial.const 4).mul v)).add (.const 8)
  have w := (((NatPolynomial.const 2).mul s).add v).add (.const 1)
  exact l.mul (charge_poly.comp w)

theorem sample_cost (hn : n ≤ r) (hd : d ≤ r) :
    cost (sampleTrace n d (a n)).2 ≤ sampleBudget r :=
  (cost_le (sample_fits hn hd)).trans (Nat.mul_le_mul_right _ (sample_length hn _ _))

end GraphCounts.Arithmetic
