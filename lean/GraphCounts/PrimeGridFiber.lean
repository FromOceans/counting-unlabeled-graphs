import GraphCounts.PrimeGrid

/-! A fixed step remembers the complementary hybrid and the old
coordinate. Every fiber of this map gives paired lengths. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
variable {k n W m : ℕ} {I : Axes k} {P J : List ℕ}
abbrev Ends (k : ℕ) := Vertex k × Vertex k

def changes (I : Axes k) (P J : List ℕ) (i : Fin k) :=
  (vertices I ×ˢ vertices I).filter fun z =>
    labelProd (hybrid i.val z.1 z.2) ∈ P ∧ labelProd (hybrid (i.val+1) z.1 z.2) ∈ J

def tracePair (i : Fin k) (z : Ends k) := (z.1 i,hybrid i.val z.2 z.1)
def traceValue (i : Fin k) (z : Ends k) := residualProd i (hybrid i.val z.1 z.2)

theorem trace_inj (g : PrimeBox I W) (i : Fin k) {z w : Ends k}
    (u : z ∈ changes I P J i) (v : w ∈ changes I P J i)
    (h : tracePair i z = tracePair i w) (t : traceValue i z = traceValue i w) : z = w := by
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp u).1
  obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp v).1
  obtain ⟨e,f⟩ := Prod.mk.inj h
  have a := grid_label_inj g (hybrid_mem x y i.val) (hybrid_mem l r i.val) (by
    rw [← (hybrid_step i z.1 z.2).1,← (hybrid_step i w.1 w.2).1]
    exact congrArg₂ Nat.mul e t)
  exact Prod.ext (by simpa only [hybrid_inv] using congrArg₂ (hybrid i.val) a f)
    (by simpa only [hybrid_inv] using congrArg₂ (hybrid i.val) f a)

def FiberLimit (I : Axes k) (W m : ℕ) (P J : List ℕ) (i : Fin k) :=
  ∀ (a b : ℕ) (T : Finset ℕ), a ∈ I i → b ∈ I i → 0 < a → 0 < b → a.Coprime b →
    (∀ t ∈ T, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧
      a*t ∈ P ∧ b*t ∈ J ∧ a*t ≤ W ∧ b*t ≤ W) →
    (∀ t ∈ T, ∃ x ∈ vertices I, t = residualProd i x) → T.card ≤ m

theorem trace_limit (g : PrimeBox I W) (d : P.Disjoint J) (i : Fin k)
    (lim : FiberLimit I W m P J i) :
    (changes I P J i).card ≤ m * ((I i).card * (vertices I).card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f := tracePair i)
  · intro z hz
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp x i,hybrid_mem y x i.val⟩
  intro q hq
  let D := (changes I P J i).filter fun z => tracePair i z = q
  have inj : Set.InjOn (traceValue i) D := by
    intro z hz w hw
    obtain ⟨x,y⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_filter.mp hw
    exact trace_inj g i x a (y.trans b.symm)
  change D.card ≤ m
  rw [← card_image_of_injOn inj]
  obtain ⟨x,y⟩ := mem_product.mp hq
  have p := g.prime i _ x
  have e := Fintype.mem_piFinset.mp y i
  have v := g.prime i _ e
  have side (z : Ends k) (hz : z ∈ D) :
      q.1 * traceValue i z ∈ P ∧ q.2 i * traceValue i z ∈ J ∧
      q.1 * traceValue i z ≤ W ∧ q.2 i * traceValue i z ≤ W := by
    obtain ⟨u,b⟩ := mem_filter.mp hz
    obtain ⟨a,c,f⟩ := mem_filter.mp u
    obtain ⟨w,t⟩ := mem_product.mp a
    have k' : q.2 i = z.2 i := by rw [← b]; simp [tracePair,hybrid]
    rw [k',← b]
    change z.1 i * _ ∈ P ∧ z.2 i * _ ∈ J ∧ z.1 i * _ ≤ W ∧ z.2 i * _ ≤ W
    rw [traceValue,(hybrid_step i z.1 z.2).1,(hybrid_step i z.1 z.2).2]
    exact ⟨c,f,g.cap _ (hybrid_mem w t _),g.cap _ (hybrid_mem w t _)⟩
  by_cases ne : D.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have s := side z hz
    have diff : q.1 ≠ q.2 i := fun b => d (b ▸ s.1) s.2.1
    refine lim _ _ _ x e p.pos v.pos ((Nat.coprime_primes p v).mpr diff) ?_ ?_
    rotate_left
    · intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      obtain ⟨u,j⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hw).1).1
      exact ⟨_,hybrid_mem u j i.val,rfl⟩
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨u,j⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hw).1).1
    have f := hybrid_mem u j i.val
    refine ⟨?_,residual_coprime g f i x,residual_coprime g f i e,side w hw⟩
    unfold traceValue residualProd
    apply prod_pos
    intro j _
    exact (g.prime j _ (Fintype.mem_piFinset.mp f j)).pos
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem trace_bound (g : PrimeBox I W) (d : P.Disjoint J) (o : 1 ∈ P ++ J)
    (l : 2*m*W ≤ n) (r : (flat n P J).rank < 2^m) (i : Fin k) :
    (changes I P J i).card ≤ m * ((I i).card * (vertices I).card) := by
  exact trace_limit g d i (fun _ _ _ _ _ u v h y _ => pair_limit d o u v h l y r)

end GraphCounts.BitLayer.OnePass.Cut
