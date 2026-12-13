import GraphCounts.IntervalProduct

/-! Evaluate the common correction factor without forming any tuple of
relation rows. The row multiplicity is a fixed power of the tape size. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Decode.Row Decode.Row.Tables Mark.Joint Finset
variable {m c t K : ℕ}

def segmentProduct (K m j : ℕ) :=
  let z := searchBand (commonRadius m K) m j
  primeProduct z.1 z.2

def blockProduct (K m : ℕ) (S : Finset ℕ) : Factor :=
  let a := productOf (segmentProduct K m) (S.sort (· ≤ ·))
  let e := power (lit m) (lit (S.card-1))
  ⟨power a.data e,a.extra⟩

theorem block_product_val [NeZero m] (K : ℕ) (S : Finset ℕ) :
    (blockProduct K m S).data.val = ∏ x ∈ rowCodes m K S, x := by
  rw [row_product]
  simp only [blockProduct,productOf,power,lit,fixed_val,segmentProduct,primeProduct_val]
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _)]
  simp [found]

theorem block_ready (K : ℕ) (S : Finset ℕ) (hs : S ⊆ range K) :
    Ready id (fun m => blockProduct K m S) := by
  have g : Ready id (fun m => productOf (segmentProduct K m) (S.sort (· ≤ ·))) := by
    apply product_ready
    intro j hj
    have le := mem_range.mp (hs (by simpa using hj))
    exact primeProduct_bound
      (a := fun m => (searchBand (commonRadius m K) m j).1)
      (b := fun m => (searchBand (commonRadius m K) m j).2)
      (rowCap_poly K) (fun m => (band_limits (m := m) j le).1)
      (fun m => (band_limits (m := m) j le).2)
  have s : Controlled id (fun m => power (lit m) (lit (S.card-1))) :=
    (scalar (v := id) (R := id) fun _ => le_rfl).power (constant _) ⟨_,.const _,fun _ => le_rfl⟩
  exact ⟨g.ctrl.power s ⟨_,NatPolynomial.var.pow (S.card-1),fun _ => le_rfl⟩,g.scan⟩

def auxProduct (K m : ℕ) (i : Fin (c+(K+K))) := primeProduct 0 (cutoff m c K i)

theorem aux_product_val (T : Tables c t K) [NeZero m] (i : Fin (c+(K+K))) :
    (auxProduct K m i).data.val = z (lists (T.layout m).aux i) := by
  have nd : (lists (T.layout m).aux i).Nodup := by
    rw [← Multiset.coe_nodup,lists,Multiset.coe_toList]
    exact (initialPrimes (cutoff m c K i)).nodup
  rw [auxProduct,primeProduct_val,Filter.zero_interval,z_nodup nd,lists,Multiset.prod_toList]
  exact (Finset.prod_val _).symm

def correctionRun (T : Tables c t K) (m : ℕ) : Factor :=
  let a := productOf (auxProduct K m) (((T.layout 1).groups none).sort (· ≤ ·))
  let b := productOf (fun j => blockProduct K m (T.schema j)) (indices t)
  ⟨bin .mul a.data b.data,a.extra+b.extra⟩

theorem correction_val (T : Tables c t K) [NeZero m] :
    (correctionRun T m).data.val = ∏ j, (T.layout m).correction j := by
  rw [Layout.correction_eq,Fintype.prod_option]
  simp only [correctionRun,bin,Event.out,Op.eval,productOf,fixed_val,aux_product_val T,
    block_product_val,indices]
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),
    ← List.prod_toFinset _ (List.nodup_finRange t)]
  have e : (List.finRange t).toFinset = univ := by ext; simp
  rw [e,Finset.sort_toFinset]
  rfl

theorem correction_ready (T : Tables c t K) : Ready id (correctionRun T) := by
  have a : Ready id (fun m => productOf (auxProduct K m)
      (((T.layout 1).groups none).sort (· ≤ ·))) := by
    apply product_ready
    intro i _
    exact primeProduct_bound (a := fun _ => 0) (b := fun m => cutoff m c K i)
      (endpoint_poly K) (fun _ => Nat.zero_le _) (fun m => cutoff_le m i)
  have b := product_ready (R := id) (f := fun m j => blockProduct K m (T.schema j))
    (indices t) (fun j _ => block_ready K _ (T.bounded j))
  obtain ⟨P,hP,p⟩ := a.scan
  obtain ⟨Q,hQ,q⟩ := b.scan
  exact ⟨a.ctrl.bin b.ctrl .mul,_,hP.add hQ,fun i => Nat.add_le_add (p i) (q i)⟩

end GraphCounts.Arithmetic
