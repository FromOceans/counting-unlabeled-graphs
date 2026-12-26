import GraphCounts.ExactWitnessLength

/-! Single-tape bit and majority tests with explicit witness lengths.
The clocks and lengths depend on the first track alone. -/
namespace GraphCounts.WordTape
open While While.Params Binary Mark.Joint Padding BitLayer

def HalfE (L : Word → Prop) :=
  ∃ (c : ℕ) (P : Sample (fun s => ticks c s + ticks c s) → Prop),
    CheckE P ∧ ∀ x, L x ↔ bit (number P x) (clock c x) = 1

def VoteE (L : Word → Prop) :=
  ∃ (c : ℕ) (P : Sample (fun s => ticks c s + 1) → Prop),
    CheckE P ∧ ∀ x, L x ↔ 2^clock c x ≤ number P x

theorem half_iff (L : Word → Prop) : HalfE L ↔ MiddleE L := by
  constructor
  · rintro ⟨c,P,v,e⟩
    have b := ticks_poly c
    refine ⟨_,_,b.add b,b,P,fun _ => by omega,
      (check_iff (b.add b) P).mp v,fun x => ?_⟩
    simpa only [← ticks_eq] using e x
  · intro h
    obtain ⟨f,j,⟨q,b,P,v,e⟩,u,g⟩ := middle_in_bit h
    obtain ⟨p,a,l⟩ := u.bound
    obtain ⟨c,m⟩ := uniform_room (b.add a)
    have y := ticks_poly c
    let d := fun x => ticks c (scale x) - j x
    have s : input.Small d := (scale_small.poly y).sub u
    have t := test_multiply b y v s
    have room : ∀ x, q (scale x) + ticks c (scale x) ≤ ticks c (scale x) + ticks c (scale x) :=
      fun x => Nat.add_le_add_right ((Nat.le_add_right _ _).trans (m x)) _
    refine ⟨c,_,(check_iff (y.add y) _).mpr (extend_check (b.add y) (y.add y) room t),
      fun x => ?_⟩
    have w : j x ≤ ticks c (scale x) :=
      (l x).trans ((Nat.le_add_left _ _).trans (m x))
    have z : d x ≤ ticks c (scale x) := Nat.sub_le _ _
    rw [g,extend_number,← ticks_eq]
    unfold number
    rw [e,multiply_count P d (ticks c) x z,move_bit _ _ _ w]

theorem vote_iff (L : Word → Prop) : VoteE L ↔ MajorityE L := by
  constructor
  · rintro ⟨c,P,v,e⟩
    have b := (ticks_poly c).add (.const 1)
    refine ⟨_,b,P,(check_iff b P).mp v,fun x => ?_⟩
    rw [e,pow_succ,ticks_eq]
    omega
  · intro h
    obtain ⟨q,b,P,t,v,u,a,e⟩ := majority_threshold h
    obtain ⟨c,m⟩ := uniform_room b
    have y := ticks_poly c
    have w : input.Large t := u
    have d := (Large.shift (scale_small.poly y)).sub w
    let Q : Sample (ticks c) → Prop :=
      fun z => value (List.ofFn z.2) < 2^ticks c (scale z.1) - t z.1
    have r : (binaryCert y).Checks Q :=
      test_rank (Preserves.large (first_input y) d) (argument (binaryCert y) true)
    have tag := test_tagged y (extend_check b y m v) r
    refine ⟨c,_,(check_iff (y.add (.const 1)) _).mpr tag,fun x => ?_⟩
    have w : number (eitherTest (extendTest m P) Q) x =
        number (extendTest m P) x + (2^ticks c (scale x) - t x) := by
      have g := tagged_count (fun w => extendTest m P ⟨x,w⟩) (fun w => Q ⟨x,w⟩)
      exact g.trans (congrArg (_ + ·) (rank_count (Nat.sub_le (2^ticks c (scale x)) (t x))))
    rw [e,w,extend_number,← ticks_eq]
    have := (a x).2.trans (Nat.pow_le_pow_right (by decide) (m x))
    omega

end GraphCounts.WordTape
