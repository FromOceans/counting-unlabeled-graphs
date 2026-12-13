import GraphCounts.MeteredStack

/-! Supply graph answers as binary words with a cost per invocation.
The decoder collects the entire nonadaptive prefix exactly once. -/
namespace GraphCounts
open Stack Binary UnaryVerifier Finset

abbrev WordOracle := ℕ → Word × ℕ

def prefixWords (g : WordOracle) (k : ℕ) :=
  let xs := (List.finRange k).map fun i : Fin k =>
    let z := g i
    (z.1,i.val+1+z.2+z.1.length)
  (xs.map Prod.fst,(xs.map Prod.snd).sum)

theorem prefixWords_eq (g : WordOracle) (h : ∀ i, (g i).1 = (a i).bits) (k : ℕ) :
    prefixWords g k = (inputs (fun i : Fin k => a i),prefixCost (fun i => (g i).2) k) := by
  apply Prod.ext
  · simp only [prefixWords,List.map_map,Function.comp_def,h,inputs,List.ofFn_eq_map]
  · simp only [prefixWords,List.map_map,Function.comp_def,h,prefixCost,
      Nat.size_eq_bits_len,← Fin.sum_univ_eq_sum_range]
    exact (Enumeration.fin k).sum _

namespace FiniteDecoder

def compute (D : FiniteDecoder) (g : WordOracle) (n : ℕ) :=
  let b := D.build n
  let xs := prefixWords g (D.width.eval n)
  let y := evaluate b.1 xs.1
  (y.1,xs.2 + (b.2 + y.2))

theorem compute_eq (D : FiniteDecoder) (g : WordOracle)
    (h : ∀ i, (g i).1 = (a i).bits) (n : ℕ) :
    D.compute g n =
      (execute (D.build n).1 (D.feed a n),
       prefixCost (fun i => (g i).2) (D.width.eval n) + ((D.build n).2 +
        ((D.build n).1.length + (D.program n).work (D.feed a n)))) := by
  simp only [compute,build_bits,prefixWords_eq g h,emit,evaluate_pack,feed]

end FiniteDecoder
end GraphCounts
