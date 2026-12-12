import Radio.Defs

namespace Radio

/-- Restrict to a component or repeat a labeling on all residue classes. -/
theorem dilation {a b d k : Int} (hd : 0 < d) :
    (∃ f, Valid (d * a) (d * b) k f) ↔ ∃ f, Valid a b k f := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun n => f (d * n), fun n => ?_⟩
    simpa only [Int.mul_add] using hf (d * n)
  · rintro ⟨f, hf⟩
    refine ⟨fun n => f (n / d), fun n => ?_⟩
    have hn : d ≠ 0 := by omega
    simpa only [Int.add_mul_ediv_left _ _ hn] using hf (n / d)

/-- Extract positive coprime steps, preserving their order. -/
theorem primitive {a b : Int} (ha : 0 < a) (hab : a < b) :
    ∃ d x y : Int, d = (Int.gcd a b : Int) ∧ 0 < d ∧ 0 < x ∧ x < y ∧
      Int.gcd x y = 1 ∧ a = d * x ∧ b = d * y := by
  let d : Int := Int.gcd a b
  have hg := Int.gcd_pos_of_ne_zero_left b (a := a) (by omega)
  have hd : 0 < d := by unfold d; omega
  have hx : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hy : d * (b / d) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  refine ⟨d, a / d, b / d, rfl, hd, ?_, ?_, Int.gcd_ediv_gcd_ediv_gcd hg, hx.symm, hy.symm⟩
  · apply Int.lt_of_mul_lt_mul_left (a := d) _ (by omega)
    rw [Int.mul_zero, hx]
    exact ha
  · apply Int.lt_of_mul_lt_mul_left (a := d) _ (by omega)
    rw [hx, hy]
    exact hab

private theorem linearValid {a b m : Int}
    (ha : 2 ≤ m * a % 7 ∧ m * a % 7 ≤ 5)
    (hb : 2 ≤ m * b % 7 ∧ m * b % 7 ≤ 5)
    (hne : m * a % 7 ≠ m * b % 7)
    (hs : m * a % 7 + m * b % 7 ≠ 7) :
    Valid a b 6 (fun n => m * n % 7) := by
  intro n
  simp only [Int.mul_add, Gap]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- One of the three slopes 1, 2, 3 sends the step classes to ±2, ±3. -/
theorem linearSix {a b : Int} (h : Good a b) : ∃ m : Int, Valid a b 6 (fun n => m*n % 7) := by
  rcases h with ⟨ha, hb, hd, hs⟩
  by_cases h1 : (a % 7 = 1 ∨ a % 7 = 6) ∨ (b % 7 = 1 ∨ b % 7 = 6)
  · by_cases h2 : (a % 7 = 2 ∨ a % 7 = 5) ∨ (b % 7 = 2 ∨ b % 7 = 5)
    · exact ⟨_, linearValid (m := 2) (by omega) (by omega) (by omega) (by omega)⟩
    · have aux (x : Int) (h : x % 7 ≠ 0) (h' : ¬ (x % 7 = 2 ∨ x % 7 = 5)) :
          2 ≤ 3 * x % 7 ∧ 3 * x % 7 ≤ 5 := by
        have : x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6 := by omega
        omega
      exact ⟨_, linearValid (m := 3) (aux a ha (fun e => h2 (.inl e)))
        (aux b hb (fun e => h2 (.inr e))) (by omega) (by omega)⟩
  · exact ⟨_, linearValid (m := 1) (by omega) (by omega) (by omega) (by omega)⟩

theorem upperSix {a b : Int} (h : Good a b) : ∃ f, Valid a b 6 f := by
  obtain ⟨m, hm⟩ := linearSix h
  exact ⟨_, hm⟩

end Radio
