import Radio.Defs

namespace Radio

/-- The extended Euclidean algorithm works for signed steps too. -/
theorem bezout {a b : Int} (h : Int.gcd a b = 1) :
    ∃ u v : Int, a * u + b * v = 1 := by
  by_cases hb : b = 0
  · subst b
    rw [Int.gcd_zero] at h
    by_cases ha : 0 < a
    · exact ⟨1, 0, by omega⟩
    · exact ⟨-1, 0, by omega⟩
  have hr : Int.gcd b (a % b) = 1 := by
    rw [Int.emod_def, Int.gcd_sub_mul_left_right, Int.gcd_comm, h]
  obtain ⟨u, v, huv⟩ := bezout hr
  refine ⟨v, u - (a / b) * v, ?_⟩
  rw [Int.emod_def, Int.sub_mul, Int.mul_assoc] at huv
  rw [Int.mul_sub]
  omega
termination_by b.natAbs
decreasing_by
  have := Int.emod_nonneg a hb
  have := Int.emod_lt a hb
  omega

end Radio
