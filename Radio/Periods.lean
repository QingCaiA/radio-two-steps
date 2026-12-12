import Radio.Exact

namespace Radio

def Period (p : Int) (f : Int → Int) : Prop := ∀ n, f (n+p) = f n

theorem timesPeriod {p : Int} {f : Int → Int} (h : Period p f)
    (k : Int) (hk : 0 ≤ k) : Period (k*p) f := by
  by_cases hz : k = 0
  · subst k
    simp [Period]
  intro n
  rw [show n+k*p = n+(k-1)*p+p by rw [Int.sub_mul, Int.one_mul]; omega, h]
  exact timesPeriod h (k-1) (by omega) n
termination_by k.toNat
decreasing_by omega

theorem component {d x y : Int} {f : Int → Int} (h : Valid (d*x) (d*y) 6 f)
    (r : Int) : Valid x y 6 (fun n => f (r+d*n)) := by
  intro n
  simpa only [Int.mul_add, ← Int.add_assoc] using h (r+d*n)

theorem componentFibers {d x y : Int} {f : Int → Int} (hg : Int.gcd x y = 1)
    (h : Valid (d*x) (d*y) 6 f) (r i j : Int) :
    f (r+d*i) = f (r+d*j) ↔ i % 7 = j % 7 :=
  lineFibers hg (component h r) i j

private theorem goodMul {x y r : Int} (hr : r % 7 ≠ 0) (h : Good x y) :
    Good (r*x) (r*y) := by
  unfold Good at *
  rw [← Int.mul_sub, ← Int.mul_add]
  exact ⟨mt (cancelSeven hr) h.1, mt (cancelSeven hr) h.2.1,
    mt (cancelSeven hr) h.2.2.1, mt (cancelSeven hr) h.2.2.2⟩

private theorem splitGcd {a b : Int} (ha : 0 < a) :
    ∃ g r q : Int, g = (Int.gcd a b : Int) ∧ 0 < g ∧ 0 < r ∧
      Int.gcd r q = 1 ∧ a = g*r ∧ b = g*q := by
  let g : Int := Int.gcd a b
  have hg := Int.gcd_pos_of_ne_zero_left b (a := a) (by omega)
  have hp : 0 < g := by unfold g; omega
  have e : g * (a / g) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have e' : g * (b / g) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  refine ⟨g, a / g, b / g, rfl, hp, ?_, Int.gcd_ediv_gcd_ediv_gcd hg, e.symm, e'.symm⟩
  apply Int.lt_of_mul_lt_mul_left (a := g) _ (by omega)
  rw [Int.mul_zero, e]
  exact ha

private theorem unitOfOther {r q : Int} (hg : Int.gcd r q = 1)
    (hq : q % 7 = 0) : r % 7 ≠ 0 := by
  obtain ⟨u,v,h⟩ := bezout hg
  intro hr
  have t := congrArg (fun x => x % 7) h
  simp only [Int.add_emod _ _ 7, Int.mul_emod r u 7, Int.mul_emod q v 7,
    hr, hq, Int.zero_mul, Int.zero_emod, Int.add_zero] at t
  contradiction

/-- Exact spectrum of (possibly non-minimal) periods, including disconnected graphs. -/
theorem periodSpectrum {a b : Int} (ha : 0 < a) (hab : a < b) (p : Int) :
    (∃ f, Labels (Edge a b) 6 f ∧ Period p f) ↔
    ReducedGood a b ∧ (p / (Int.gcd (Int.gcd a b : Int) p : Int)) % 7 = 0 := by
  obtain ⟨d,x,y,he,hd,_,_,hg,ea,eb⟩ := primitive ha hab
  obtain ⟨g,r,q,he',hp,hr,hg',ed,ep⟩ := splitGcd (b := p) hd
  have cond : ReducedGood a b ↔ Good x y := by
    unfold ReducedGood
    rw [← he, ea, eb, Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega),
      Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega)]
  have divp : p / (Int.gcd (Int.gcd a b : Int) p : Int) = q := by
    rw [← he, ← he', ep, Int.mul_ediv_cancel_left _ (show g ≠ 0 by omega)]
  rw [cond, divp]
  constructor
  · rintro ⟨f,hf,ht⟩
    have h := (graphIff ha hab f).mp hf
    rw [ea, eb] at h
    refine ⟨necessary hg (component h 0), ?_⟩
    have t := timesPeriod ht r (by omega) 0
    rw [show r*p = d*q by rw [ep, ed]; grind only] at t
    have eq := (componentFibers hg h 0 q 0).mp (by simpa only [Int.mul_zero, Int.add_zero] using t)
    exact eq
  · rintro ⟨h,hq⟩
    obtain ⟨m, hm⟩ := linearSix (goodMul (unitOfOther hg' hq) h)
    refine ⟨fun n => m*(n/g) % 7, (graphIff ha hab _).mpr ?_, ?_⟩
    · rw [ea, eb, ed, Int.mul_assoc g r x, Int.mul_assoc g r y]
      intro n
      simpa only [Int.add_mul_ediv_left _ _ (show g ≠ 0 by omega)] using hm (n/g)
    · intro n
      dsimp only
      rw [ep, Int.add_mul_ediv_left _ _ (show g ≠ 0 by omega), Int.mul_add, Int.add_emod,
        Int.mul_emod m q, hq, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.emod_emod]

end Radio
