import GraphCounts.LayerMachine

/-! The first layer as a computation on a supplied answer function.
Correctness of its entries is unnecessary for this running-time proof. -/
namespace GraphCounts.While.Params
open Binary
variable {X Y : Type} {C : Params X} {D : Params Y}
variable {o : X → ℕ → ℕ} {d n : X → ℕ}

def Reads (C : Params X) (o : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃D : Params Y⦄ ⦃t : Y → X⦄, Preserves C D t →
    ∀ {i : Y → ℕ}, D.Small i → D.Large (fun z => o (t z) (i z))

theorem Reads.pull {t : Y → X} (g : C.Reads o) (w : Preserves C D t) :
    D.Reads (fun y => o (t y)) := by
  intro Z E s v i b
  exact g (w.trans v) b

theorem graph_reads (C : Params X) (g : GraphTapePoly) : C.Reads (fun _ => a) := by
  intro Y D t w i b
  exact b.graph g

def oracleRow (d : ℕ) (o : ℕ → ℕ) := samples d (fun j => o (query d j))

theorem oracle_row_large (g : C.Reads o) (h : C.Small d)
    (j : ∀ z, Fin (2*d z+1)) (c : C.Small (fun z => (j z).val)) :
    C.Large (fun z => oracleRow (d z) (o z) (j z).val) := by
  have k := h.origin.add c
  have u := g (Preserves.refl C) k
  have v := ((k.fact.mul u).div (Large.shift (k.pairs.sub (k.mul h)))).mod (Large.shift k)
  unfold Large
  convert h.large.branch v u using 1
  funext z
  simp only [oracleRow,samples,cacheRow_eq _ (j z).isLt,dif_pos (j z).isLt,query,cut,id_eq]
  split_ifs <;> first | rfl | omega

theorem oracle_coeff_large (g : C.Reads o) (h : C.Small d)
    (j : ∀ z, Fin (2*d z+1)) (c : C.Small (fun z => (j z).val)) :
    C.Large (fun z => interpolate (start (d z)) (2*d z) (oracleRow (d z) (o z)) (j z).val) := by
  have b := (Small.const C 2).mul h
  exact interpolate_large h.origin b (fun z => oracleRow (d z) (o z))
    (oracle_row_large (g.pull (projection b.succ)) (h.weaken b.succ)
      (fun z => z.2) (index_small b.succ)) j c

theorem oracle_weight_large (g : C.Reads o) (b : C.Small n) (h : C.Small d) :
    C.Large (fun z => recoverWeight (n z) (d z) (fun j => o z (query (d z) j))) := by
  have s := ((Small.const C 2).mul h).succ
  have t := oracle_coeff_large (g.pull (projection s)) (h.weaken s) (fun z => z.2)
    (index_small s)
  have e := sum s (fun z i => fastChoose (n z) i *
    interpolate (start (d z)) (2*d z) (oracleRow (d z) (o z)) i)
    (((b.weaken s).choose (index_small s)).mul t)
  exact (e.mul (Large.shift b.pairs)).div (Large.shift (b.mul h))

end GraphCounts.While.Params
