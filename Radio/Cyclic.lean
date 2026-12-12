import Radio.Periods

namespace Radio

abbrev Vertex (p : Int) := {i : Int // 0 ≤ i ∧ i < p}

def project {p : Int} (hp : 0 < p) (n : Int) : Vertex p :=
  ⟨n % p, Int.emod_nonneg n (by omega), Int.emod_lt_of_pos n hp⟩

/-- The image of the two-step graph under reduction modulo p. -/
def Circulant (a b p : Int) (v w : Vertex p) : Prop :=
  ∃ n m : Int, n % p = v.val ∧ m % p = w.val ∧ Edge a b n m

private theorem smallDiff {p x y : Int} (h : x % p = y % p) (lo : -p < x-y)
    (hi : x-y < p) : x = y := by
  have u := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  by_cases he : y ≤ x
  · rw [Int.emod_eq_of_lt (by omega) hi] at u
    omega
  have v := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at v
  omega

private theorem reduce {p : Int} {f : Int → Int} (ht : Period p f) (n : Int) :
    f (n % p) = f n := by
  have mul (k : Int) : Period (k*p) f := by
    by_cases h : 0 ≤ k
    · exact timesPeriod ht k h
    intro x
    have e := timesPeriod ht (-k) (by omega) (x+k*p)
    rw [Int.neg_mul, Int.add_neg_cancel_right] at e
    exact e.symm
  have e := mul (n/p) (n%p)
  rw [Int.mul_comm, Int.emod_add_mul_ediv] at e
  exact e.symm

theorem cyclicLift {a b p k : Int} (ha : 0 < a) (hab : a < b) (hp : 2*b < p) :
    (∃ f, Labels (Circulant a b p) k f) ↔ ∃ f, Labels (Edge a b) k f ∧ Period p f := by
  have pos : 0 < p := by omega
  let q := project pos
  have lift {n m : Int} (e : Edge a b n m) : Circulant a b p (q n) (q m) :=
    ⟨n,m,rfl,rfl,e⟩
  constructor
  · rintro ⟨f,hr,hg,hn⟩
    refine ⟨fun n => f (q n), ⟨fun n => hr (q n), fun _ _ e => hg _ _ (lift e), ?_⟩, ?_⟩
    · intro v w z ew ez ne
      apply hn (q v) (q w) (q z) (lift ew) (lift ez)
      intro e
      have eq : w % p = z % p := congrArg Subtype.val e
      unfold Edge at ew ez
      exact ne (smallDiff eq (by omega) (by omega))
    · intro n
      exact congrArg f (show q (n+p) = q n from Subtype.ext (Int.add_emod_right n p))
  · rintro ⟨f,⟨hr,hg,hn⟩,ht⟩
    have pick {v w : Vertex p} (e : Circulant a b p v w) :
        ∃ m, Edge a b v.val m ∧ m % p = w.val := by
      obtain ⟨i,j,hi,hj,he⟩ := e
      refine ⟨v.val - (i-j), ?_, ?_⟩
      · unfold Edge at *
        rwa [show v.val - (v.val - (i-j)) = i-j by omega]
      · rw [← hj, Int.emod_eq_emod_iff_emod_sub_eq_zero,
          show v.val - (i-j) - j = v.val - i by omega]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
          ((Int.emod_eq_of_lt v.property.1 v.property.2).trans hi.symm)
    refine ⟨fun v => f v.val, fun v => hr v.val, ?_, ?_⟩
    · intro v w e
      obtain ⟨m,he,hm⟩ := pick e
      dsimp only
      rw [← hm, reduce ht]
      exact hg _ _ he
    · intro v w z ew ez ne
      obtain ⟨i,ei,hi⟩ := pick ew
      obtain ⟨j,ej,hj⟩ := pick ez
      dsimp only
      rw [← hi, ← hj, reduce ht, reduce ht]
      exact hn _ _ _ ei ej (fun e => ne (Subtype.ext (hi.symm.trans
        ((congrArg (fun x => x % p) e).trans hj))))

/-- This detects exactly span six, leaving larger optima unspecified. -/
theorem circulantSix {a b p : Int} (ha : 0 < a) (hab : a < b) (hp : 2*b < p) :
    ((∃ f, Labels (Circulant a b p) 6 f) ∧
      ∀ k f, Labels (Circulant a b p) k f → 6 ≤ k) ↔
    ReducedGood a b ∧ (p / (Int.gcd (Int.gcd a b : Int) p : Int)) % 7 = 0 := by
  rw [← periodSpectrum ha hab p, cyclicLift ha hab hp]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro k f hf
  obtain ⟨g,hg,_⟩ := (cyclicLift ha hab hp).mp ⟨f,hf⟩
  rcases exactSpan ha hab with ⟨_,_,lo⟩ | ⟨_,_,lo⟩
  · exact lo k g hg
  · have := lo k g hg
    omega

end Radio
