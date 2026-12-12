import Radio.Grid
import Radio.Bezout

namespace Radio

theorem crossAt {a b k : Int} {f : Int → Int} (h : Valid a b k f) (n : Int) :
    Cross (f n) (f (n+a)) (f (n+b)) (f (n-a)) (f (n-b)) := by
  have h0 := h n
  have h1 := h (n-a)
  have h2 := h (n-b)
  have h3 := (h (n-a-b)).2.2.2.2.2.2
  rw [show n-a-b+a = n-b by omega, Int.sub_add_cancel] at h3
  rw [Int.sub_add_cancel] at h1
  rw [Int.sub_add_cancel, show n-b+a+b = n+a by omega] at h2
  unfold Cross Gap
  simp only [Gap] at h0 h1 h2
  grind only

theorem liftGrid {a b : Int} {f : Int → Int} (h : Valid a b 6 f) :
    Grid (fun i j => f (a*i + b*j)) := by
  refine ⟨fun i j => (h _).1, fun i j => ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  rw [show a*i+a+b*j = a*i+b*j+a by omega, show a*i+(b*j+b) = a*i+b*j+b by omega,
    show a*i-a+b*j = a*i+b*j-a by omega, show a*i+(b*j-b) = a*i+b*j-b by omega]
  exact crossAt h _

private theorem dropOffset {c x y : Int} (h : (c+x)%7 = (c+y)%7) :
    x % 7 = y % 7 := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h ⊢
  rwa [show x-y = c+x-(c+y) by omega]

theorem lineRigidity {a b : Int} {f : Int → Int} (hg : Int.gcd a b = 1)
    (h : Valid a b 6 f) :
    ∃ m : Int, m % 7 ≠ 0 ∧ Slopes (m*a % 7) (m*b % 7) ∧
      ∀ n : Int, f n = (f 0 + m*n) % 7 := by
  obtain ⟨s,t,hs,hf⟩ := affineGrid (liftGrid h)
  simp only [Int.mul_zero, Int.add_zero] at hf
  obtain ⟨u,v,hg'⟩ := bezout hg
  let m := s*u + t*v
  have eq (n : Int) : f n = (f 0 + m*n) % 7 := by
    have he := hf (u*n) (v*n)
    rw [← Int.mul_assoc a, ← Int.mul_assoc b, ← Int.add_mul, hg', Int.one_mul] at he
    unfold m
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, ← Int.add_assoc]
    exact he
  have hx : m*a % 7 = s := by
    have q := hf 1 0
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, eq a] at q
    have := hs.1
    exact (dropOffset q).trans (Int.emod_eq_of_lt (by omega) (by omega))
  have hy : m*b % 7 = t := by
    have q := hf 0 1
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, eq b] at q
    have := hs.2.1
    exact (dropOffset q).trans (Int.emod_eq_of_lt (by omega) (by omega))
  refine ⟨m, ?_, by rw [hx, hy]; exact hs, eq⟩
  intro hm
  rw [Int.mul_emod, hm, Int.zero_mul] at hx
  have := hs.1
  omega

/-- A nonzero residue acts injectively modulo seven. -/
theorem cancelSeven {m x : Int} (hm : m % 7 ≠ 0) (he : m*x % 7 = 0) : x % 7 = 0 := by
  rw [Int.mul_emod] at he
  have hm' : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 :=
    by omega
  rcases hm' with e|e|e|e|e|e <;> rw [e] at he <;> omega

theorem lineFibers {a b : Int} {f : Int → Int} (hg : Int.gcd a b = 1)
    (h : Valid a b 6 f) (x y : Int) : f x = f y ↔ x % 7 = y % 7 := by
  obtain ⟨m,hm,_,hf⟩ := lineRigidity hg h
  rw [hf x, hf y, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show f 0 + m*x - (f 0 + m*y) = m*(x-y) by rw [Int.mul_sub]; omega,
    Int.emod_eq_emod_iff_emod_sub_eq_zero (m := x)]
  refine ⟨cancelSeven hm, fun e => ?_⟩
  rw [Int.mul_emod, e, Int.mul_zero]
  rfl

theorem necessary {a b : Int} {f : Int → Int} (hg : Int.gcd a b = 1)
    (h : Valid a b 6 f) : Good a b := by
  have ⟨_, ha, hb, _, _, hs, hd⟩ := h 0
  simp only [Int.zero_add, Gap] at ha hb hd hs
  have hx := mt (lineFibers hg h 0 a).mpr (show f 0 ≠ f a by omega)
  have hy := mt (lineFibers hg h 0 b).mpr (show f 0 ≠ f b by omega)
  have hz := mt (lineFibers hg h a b).mpr hd
  have hw := mt (lineFibers hg h 0 (a+b)).mpr hs
  unfold Good
  omega

private theorem reaches (m c : Int) (hm : m % 7 ≠ 0) :
    ∃ x : Int, (c + m*x) % 7 = 6 := by
  have hv : ∃ u : Int, m*u % 7 = 1 := by
    have h : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 :=
      by omega
    rcases h with e|e|e|e|e|e
    · exact ⟨1, by omega⟩
    · exact ⟨4, by omega⟩
    · exact ⟨5, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨6, by omega⟩
  obtain ⟨u,hu⟩ := hv
  refine ⟨u*(6-c), ?_⟩
  rw [← Int.mul_assoc, Int.add_emod, Int.mul_emod, hu, Int.one_mul]
  omega

theorem lowerSix {a b k : Int} {f : Int → Int} (hg : Int.gcd a b = 1)
    (h : Valid a b k f) : 6 ≤ k := by
  by_cases hc : 6 ≤ k
  · exact hc
  have h6 : Valid a b 6 f := fun n =>
    ⟨⟨(h n).1.1, by have := (h n).1; omega⟩, (h n).2⟩
  obtain ⟨m,hm,_,hf⟩ := lineRigidity hg h6
  obtain ⟨x,hx⟩ := reaches m (f 0) hm
  have e := (hf x).trans hx
  have := (h x).1
  omega

end Radio
