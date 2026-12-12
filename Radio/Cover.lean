import Radio.Grid

namespace Radio

universe u

/-- Span at most k, a gap of two on every edge and distinct labels on
    distinct neighbours of each vertex. -/
def Labels {V : Type u} (E : V → V → Prop) (k : Int) (f : V → Int) : Prop :=
  (∀ v, 0 ≤ f v ∧ f v ≤ k) ∧ (∀ v w, E v w → Gap (f v) (f w)) ∧
    ∀ v w z, E v w → E v z → w ≠ z → f w ≠ f z

/-- A surjective grid projection that is bijective on each neighbourhood.
    The four directions are listed east, north, west, south. -/
structure Cover {V : Type u} (E : V → V → Prop) (p : Int → Int → V) : Prop where
  onto : ∀ v, ∃ i j, p i j = v
  loopless : ∀ v, ¬ E v v
  neighbours : ∀ i j w, E (p i j) w ↔
    w = p (i+1) j ∨ w = p i (j+1) ∨ w = p (i-1) j ∨ w = p i (j-1)
  distinct : ∀ i j,
    p (i+1) j ≠ p i (j+1) ∧ p (i+1) j ≠ p (i-1) j ∧ p (i+1) j ≠ p i (j-1) ∧
    p i (j+1) ≠ p (i-1) j ∧ p i (j+1) ≠ p i (j-1) ∧ p (i-1) j ≠ p i (j-1)

variable {V : Type u} {E : V → V → Prop} {p : Int → Int → V}

/-- Pullback along a cover preserves and reflects all local labeling conditions. -/
theorem labelsGrid (h : Cover E p) (f : V → Int) :
    Labels E 6 f ↔ Grid (fun i j => f (p i j)) := by
  constructor
  · rintro ⟨hr, hg, hn⟩
    refine ⟨fun i j => hr (p i j), ?_⟩
    intro i j
    have a := (h.neighbours i j (p (i+1) j)).mpr (.inl rfl)
    have b := (h.neighbours i j (p i (j+1))).mpr (.inr (.inl rfl))
    have d := (h.neighbours i j (p (i-1) j)).mpr (.inr (.inr (.inl rfl)))
    have e := (h.neighbours i j (p i (j-1))).mpr (.inr (.inr (.inr rfl)))
    obtain ⟨ab, ad, ae, bd, be, de⟩ := h.distinct i j
    exact ⟨hg _ _ a, hg _ _ b, hg _ _ d, hg _ _ e,
      hn _ _ _ a b ab, hn _ _ _ a d ad, hn _ _ _ a e ae,
      hn _ _ _ b d bd, hn _ _ _ b e be, hn _ _ _ d e de⟩
  · rintro ⟨hr, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      obtain ⟨i, j, rfl⟩ := h.onto v
      exact hr i j
    · intro v w hw
      obtain ⟨i, j, rfl⟩ := h.onto v
      obtain ⟨a, b, d, e, _⟩ := hc i j
      rcases (h.neighbours i j w).mp hw with rfl | rfl | rfl | rfl
      · exact a
      · exact b
      · exact d
      · exact e
    · intro v w z hw hz hne
      obtain ⟨i, j, rfl⟩ := h.onto v
      obtain ⟨_, _, _, _, ab, ad, ae, bd, be, de⟩ := hc i j
      rcases (h.neighbours i j w).mp hw with rfl | rfl | rfl | rfl <;>
        rcases (h.neighbours i j z).mp hz with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hne rfl) | assumption | exact Ne.symm (by assumption)

/-- A six-span labeling exists exactly when one admissible linear form
    modulo seven is constant on every fibre of the given cover. -/
theorem coverCriterion (h : Cover E p) :
    (∃ f, Labels E 6 f) ↔
      ∃ s t, Slopes s t ∧ ∀ i j x y, p i j = p x y →
        (s*i + t*j) % 7 = (s*x + t*y) % 7 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨s, t, hs, hv⟩ := affineGrid ((labelsGrid h f).mp hf)
    refine ⟨s, t, hs, ?_⟩
    intro i j x y he
    have hm := (hv i j).symm.trans ((congrArg f he).trans (hv x y))
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hm ⊢
    rw [show s*i + t*j - (s*x + t*y) =
      f (p 0 0) + s*i + t*j - (f (p 0 0) + s*x + t*y) by omega]
    exact hm
  · rintro ⟨s, t, hs, he⟩
    let x (v : V) := Classical.choose (h.onto v)
    have liftY (v : V) : ∃ j, p (x v) j = v := Classical.choose_spec (h.onto v)
    let y (v : V) := Classical.choose (liftY v)
    let f (v : V) := (s*x v + t*y v) % 7
    have hf (i j) : f (p i j) = (s*i + t*j) % 7 :=
      he _ _ _ _ (Classical.choose_spec (liftY (p i j)))
    refine ⟨f, (labelsGrid h f).mpr ((gridIff _).mpr ⟨s, t, hs, ?_⟩)⟩
    intro i j
    simp only [hf, Int.mul_zero, Int.zero_add, Int.zero_emod]

end Radio
