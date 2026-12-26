import GraphCounts.DenseOrders

/-! Every binary answer word represents exactly one admissible table.
For a graph input, the same word comes from one selector on orders,
independent of the target. -/
namespace GraphCounts.BitLayer.Compact.Dense
open Finset Triangle Taper
open scoped Classical
variable {D m d : ℕ}

noncomputable def observe (p : 2^24 ≤ D) (x : Family m) (q : Probe m) : Bool :=
  decide (bit (evaluate q.1.val (addr p q) (liftRow q.1.val (unpack (x q.1))))
    (q.2.digitAt (addr p q)) = 1)

theorem bijective (p : 2^24 ≤ D) (m : ℕ) : Function.Bijective (observe p (m := m)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [family_card,Fintype.card_fun,Fintype.card_bool,probe_card]⟩
  intro x y g
  funext j
  apply unpack_inj
  intro i b
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (pad j.val))
  refine informative p _ _ _ (bounded (fits_unpack (x j))) (bounded (fits_unpack (y j))) ?_ i b
  intro c
  have v := congrFun g (⟨j,c⟩ : Probe m)
  simp only [observe,addr,decide_eq_decide] at v
  unfold Same bit
  unfold bit at v
  omega

noncomputable def inverse (p : 2^24 ≤ D) (v : Probe m → Bool) : Family m :=
  (Equiv.ofBijective _ (bijective p m)).symm v

theorem inverse_ok (p : 2^24 ≤ D) (x : Family m) : inverse p (observe p x) = x :=
  (Equiv.ofBijective _ (bijective p m)).symm_apply_apply _

noncomputable def index (p : 2^24 ≤ D) (N : ℕ) :=
  ∑ q : Probe (N+1), if addr p q = N then
    cut N q.1.val + (skip q.1.val-pad q.1.val + q.2.digitAt N) else 0

noncomputable def query (p : 2^24 ≤ D) (N : ℕ) :=
  bit (N.factorial * GraphCounts.a N) (index p N)

theorem selected (p : 2^24 ≤ D) (c : Cell d) :
    index p (order p c) = cut (order p c) d + (skip d-pad d+c.digitAt (order p c)) := by
  have e := (increasing p).id_le d
  let j : Fin (order p c+1) := ⟨d,Nat.lt_succ_of_le (e.trans (order_bounds p c).1)⟩
  let q : Probe (order p c+1) := ⟨j,c⟩
  have g : addr p q = order p c := rfl
  rw [index,sum_eq_single q,if_pos g]
  · intro k _ h
    exact if_neg (fun t => h (addr_inj p _ (t.trans g.symm)))
  · simp

theorem read (p : 2^24 ≤ D) (c : Cell d) :
    query p (order p c) = bit (evaluate d (order p c) (value d)) (c.digitAt (order p c)) := by
  have hd : 1 ≤ d := (Nat.succ_le_succ (Nat.zero_le _)).trans c.valid.1
  have l := (start_bounds p d).1.trans (order_bounds p c).1
  have u : order p c+1 ≤ 2^(5*(d+1)) :=
    (order_bounds p c).2.trans_le ((start_bounds p (d+1)).2.trans (upper hd))
  have e := low_bit ((order p c).factorial * GraphCounts.a (order p c) / 2^cut (order p c) d)
    (c.height_bound l u)
  rw [sample_wide hd l u,Taper.scale _ _ hd] at e
  rw [query,selected]
  unfold bit at e ⊢
  rw [pow_add 2 (skip d-pad d),Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.div_div_eq_div_mul,← pow_add,← pow_add] at e
  exact e.symm

def encode {x : ℕ → ℕ} (a : Fits d x) : Row d := fun i =>
  ⟨x i.val / 2^zeros d i.val,by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,width,Nat.sub_add_cancel (zeros_top i.isLt)]
    exact (a _ i.isLt).2⟩

theorem encode_ok {x : ℕ → ℕ} (a : Fits d x) (i : ℕ) (b : i < d) :
    unpack (encode a) i = x i := by
  rw [Triangle.unpack,dif_pos b]
  exact Nat.mul_div_cancel' (a i b).1

noncomputable def graphs (m : ℕ) : Family m := fun i => encode (fits_graph i.val)
noncomputable def word (p : 2^24 ≤ D) (m : ℕ) (q : Probe m) : Bool := decide (query p (addr p q) = 1)

theorem actual (p : 2^24 ≤ D) (m : ℕ) : word p m = observe p (graphs m) := by
  funext q
  have g : evaluate q.1.val (addr p q) (liftRow q.1.val (unpack (graphs m q.1))) =
      evaluate q.1.val (addr p q) (value q.1.val) := by
    apply sum_congr rfl
    intro i hi
    rw [liftRow,graphs,encode_ok _ _ (mem_range.mp hi)]
    rfl
  rw [word,observe,g,addr,read]

theorem exact_table (p : 2^24 ≤ D) (m : ℕ) : inverse p (word p m) = graphs m := by
  rw [actual,inverse_ok]

end GraphCounts.BitLayer.Compact.Dense
