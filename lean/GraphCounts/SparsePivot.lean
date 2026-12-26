import GraphCounts.SparseSearch

namespace GraphCounts.BitLayer.Sparse
variable {G I : Type} [AddCommGroup G] {t : ℕ}

def reduceAt (j : Fin t) : RingAt t →+* RingAt (j.val+1) :=
  ZMod.castHom (Nat.pow_dvd_pow 2 j.isLt) _

theorem reduce_val (j : Fin t) (x : RingAt t) :
    (reduceAt j x).val = x.val % 2^(j.val+1) := by
  rw [reduceAt,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

def rowAt (f : G →+ RingAt t) (j : Fin t) : G →+ RingAt (j.val+1) :=
  (reduceAt j).toAddMonoidHom.comp f

def pick (is : List I) (g : I → G) (f : G →+ RingAt t) : Option (Fin t × I) :=
  match e : search is (fun i => (f (g i)).val) t with
  | none => none
  | some (j,p) => some (⟨j,(search_some e).1⟩,p)

variable {is : List I} {g : I → G} {f : G →+ RingAt t}

theorem skip_zero (all : ∀ i, i ∈ is) (h : pick is g f = none) :
    span g ≤ f.ker := by
  unfold pick at h
  split at h
  · next e =>
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have q := search_none e i (all i)
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _),ZMod.val_eq_zero] at q
    exact q
  · contradiction

theorem picked (all : ∀ i, i ∈ is) {j : Fin t} {p : I}
    (h : pick is g f = some (j,p)) :
    Pivot g (rowAt f j) p ∧ rowAt f j (g p) = half j.val := by
  unfold pick at h
  split at h
  · contradiction
  · next k q e =>
    obtain ⟨lt,_,hp,hs⟩ := search_some e
    cases h
    let l : Fin t := ⟨k,lt⟩
    have v (i : I) : (rowAt f l (g i)).val = (f (g i)).val % 2^(k+1) :=
      reduce_val l _
    have b : rowAt f l (g p) = half k :=
      ZMod.val_injective _ ((v p).trans (hp.trans (half_val k).symm))
    refine ⟨⟨?_,?_,?_⟩,b⟩
    · intro hz
      have he := congrArg ZMod.val (b.symm.trans hz)
      rw [half_val,ZMod.val_zero] at he
      exact (by positivity : 0 < (2:ℕ)^k).ne' he
    · exact (congrArg₂ (· + ·) b b).trans (half_twice _)
    · intro i
      rcases hs i (all i) with u|u
      · exact .inl ((ZMod.val_eq_zero _).mp ((v i).trans u))
      · exact .inr (ZMod.val_injective _ ((v i).trans (u.trans ((v p).trans hp).symm)))

end GraphCounts.BitLayer.Sparse
