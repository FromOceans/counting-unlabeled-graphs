import GraphCounts.WitnessValidity
import GraphCounts.CertificateRead

/-! Uniform verification of the two matrices. All four nested loops
range over vertices and each matrix access scans the input word. -/
namespace GraphCounts.PairCert
open While While.Params

theorem check_entry {X : Type} {C : Params X} {n : X → ℕ}
    {w : (x : X) → Bits (n x)} (s : C.Small n)
    (a : C.Easy (fun x => List.ofFn (w x))) (b : Bool)
    {i j : (x : X) → Fin (n x)}
    (u : C.Small (fun x => (i x).val)) (v : C.Small (fun x => (j x).val)) :
    C.Checks (fun x => entry (w x) b (i x) (j x)) := by
  have offset : C.Small (fun x => (pos b (i x) (j x)).val) := by
    cases b
    · exact v.add (s.mul u)
    · exact (s.mul s).add (v.add (s.mul u))
  apply (a.bit offset).congr
  intro x
  simp [entry]

theorem check_valid : (certificates width_poly).Checks (fun z => valid z.2) := by
  let C := certificates width_poly
  have s : C.Small (fun z => z.1) := argument C false
  have a : C.Easy (fun z => List.ofFn z.2) := argument C true
  have t := s.weaken s
  have r := t.weaken t
  have d := r.weaken r
  have ai := a.weaken s
  have aj := ai.weaken t
  have i := index_small s
  have j := index_small t
  have k := index_small r
  have l := index_small d
  unfold valid
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_))
  · apply all_fin s
    apply any_fin t
    exact check_entry r aj false (i.weaken t) j
  · apply all_fin s
    exact (check_entry t ai true i i).not
  · apply all_fin s
    apply all_fin t
    exact (check_entry r aj true (i.weaken t) j).imp (check_entry r aj true j (i.weaken t))
  · apply all_fin s
    apply all_fin t
    apply all_fin r
    apply all_fin d
    have aw := (aj.weaken r).weaken d
    have sw := d.weaken d
    have x := ((i.weaken t).weaken r).weaken d
    have y := (j.weaken r).weaken d
    have z := k.weaken d
    refine Checks.imp (check_entry sw aw false x z) (Checks.imp (check_entry sw aw false y l)
      (Checks.and ?_ (Checks.iff (check_entry sw aw true x y) (check_entry sw aw true z l))))
    exact ((x.eq y).iff (z.eq l)).congr (fun _ => by simp only [Fin.ext_iff])

theorem scaled_counting : UnaryCounting (fun n => n.factorial * a n) := by
  have h := cert_count width_poly check_valid
  simpa only [valid_count] using h

end GraphCounts.PairCert
