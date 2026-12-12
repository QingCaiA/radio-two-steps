import Radio.Local

namespace Radio

def Slopes (s t : Int) : Prop :=
  (2 ≤ s ∧ s ≤ 5) ∧ (2 ≤ t ∧ t ≤ 5) ∧ s ≠ t ∧ s+t ≠ 7

private theorem constant {g : Int → Int} (h : ∀ i, g (i+1) = g i) (i : Int) :
    g i = g 0 := by
  by_cases hp : 0 < i
  · have e : g i = g (i-1) := by simpa using h (i-1)
    exact e.trans (constant h (i-1))
  by_cases hn : i < 0
  · exact (h i).symm.trans (constant h (i+1))
  rw [show i = 0 by omega]
termination_by i.natAbs
decreasing_by all_goals omega

private theorem flat {g : Int → Int → Int}
    (hx : ∀ i j, g (i+1) j = g i j) (hy : ∀ i j, g i (j+1) = g i j) (i j : Int) :
    g i j = g 0 0 :=
  (constant (g := fun x => g x j) (fun x => hx x j) i).trans
    (constant (g := fun y => g 0 y) (hy 0) j)

private theorem subtract {a b c d : Int} (h : (a + b) % 7 = (c + d) % 7) :
    (a - c) % 7 = (d - b) % 7 := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h ⊢
  rw [show a - c - (d - b) = a + b - (c + d) by omega, h]

/-- Global rigidity, without any periodicity assumption. -/
theorem affineGrid {f : Int → Int → Int} (h : Grid f) :
    ∃ s t, Slopes s t ∧ ∀ i j, f i j = (f 0 0 + s*i + t*j) % 7 := by
  let dx := fun i j => (f (i+1) j - f i j) % 7
  let dy := fun i j => (f i (j+1) - f i j) % 7
  have hx : ∀ i j, dx i j = dx 0 0 := by
    apply flat
    · intro i j
      simpa only [dx, Int.add_sub_cancel] using subtract (localLaw h (i+1) j).1
    · intro i j
      have w := (localLaw h i j).2.2.1
      rw [Int.add_comm (f i j), Int.add_comm (f (i+1) j)] at w
      exact subtract w
  have hy : ∀ i j, dy i j = dy 0 0 := by
    apply flat
    · intro i j
      have w := (localLaw h i j).2.2.1
      rw [Int.add_comm (f i j)] at w
      exact subtract w
    · intro i j
      simpa only [dy, Int.add_sub_cancel] using subtract (localLaw h i (j+1)).2.1
  let s := dx 0 0
  let t := dy 0 0
  let g := fun i j => (f i j - s*i - t*j) % 7
  have e : ∀ i j, g i j = g 0 0 := by
    apply flat
    · intro i j
      have p : (f (i+1) j - f i j) % 7 = s := hx i j
      unfold g
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.mul_add, Int.mul_one]
      rw [show f (i+1) j - (s*i+s) - t*j - (f i j - s*i - t*j) =
        (f (i+1) j - f i j) - s by omega]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by rw [p, ← p, Int.emod_emod])
    · intro i j
      have p : (f i (j+1) - f i j) % 7 = t := hy i j
      unfold g
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.mul_add, Int.mul_one]
      rw [show f i (j+1) - s*i - (t*j+t) - (f i j - s*i - t*j) =
        (f i (j+1) - f i j) - t by omega]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by rw [p, ← p, Int.emod_emod])
  have val (i j) : f i j = (f 0 0 + s*i + t*j) % 7 := by
    have u := e i j
    simp only [g, Int.mul_zero, Int.sub_zero] at u
    have b := h.1 i j
    conv => lhs; rw [← Int.emod_eq_of_lt b.1 (show f i j < 7 by omega)]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at u ⊢
    rw [show f i j - (f 0 0 + s*i + t*j) = f i j - s*i - t*j - f 0 0 by omega, u]
  refine ⟨s, t, ?_, val⟩
  have bounds := (localLaw h 0 0).2.2.2
  change 2 ≤ s ∧ s ≤ 5 ∧ 2 ≤ t ∧ t ≤ 5 at bounds
  have neq := (h.2 0 0).2.2.2.2.1
  have opp := (h.2 0 0).2.2.2.2.2.2.1
  rw [val (0+1) 0, val 0 (0+1)] at neq
  rw [val (0+1) 0, val 0 (0-1)] at opp
  simp at neq opp
  unfold Slopes
  omega

theorem gridIff (f : Int → Int → Int) : Grid f ↔
    ∃ s t, Slopes s t ∧ ∀ i j, f i j = (f 0 0 + s*i + t*j) % 7 := by
  refine ⟨affineGrid, ?_⟩
  rintro ⟨s, t, hs, hf⟩
  unfold Slopes at hs
  constructor
  · intro i j
    rw [hf i j]
    omega
  · intro i j
    rw [hf i j, hf (i+1) j, hf i (j+1), hf (i-1) j, hf i (j-1)]
    simp only [Cross, Gap, Int.mul_add, Int.mul_sub, Int.mul_one]
    repeat' apply And.intro
    all_goals omega

end Radio
