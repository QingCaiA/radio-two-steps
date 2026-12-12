import Radio.Defs
import Radio.Bezout

namespace Radio

/-! An eight-label construction by rounding rational slopes. -/

namespace Seven

def label (d k n : Int) : Int := (k * n / d) % 8

/-- A step has circular separation at least p on the unrounded scale. -/
private def Safe (d k x p : Int) : Prop :=
  ∃ q : Int, p * d ≤ k*x - q * (8*d) ∧ k*x - q * (8*d) ≤ (8-p)*d

/-- Rounding down at each endpoint preserves integer lower bounds on
circular separation, hence also the same bounds on the line. -/
private theorem apart {d k x p : Int} (hd : 0 < d) (hs : Safe d k x p) (n : Int) :
    label d k n + p ≤ label d k (n+x) ∨ label d k (n+x) + p ≤ label d k n := by
  obtain ⟨q, hlo, hhi⟩ := hs
  have e := Int.ediv_mul_le (k*n) (by omega : d ≠ 0)
  have f := Int.lt_ediv_add_one_mul_self (k*n) hd
  have g := Int.ediv_mul_le (k*(n+x)) (by omega : d ≠ 0)
  have h := Int.lt_ediv_add_one_mul_self (k*(n+x)) hd
  have lo : k*n/d + p + 8*q ≤ k*(n+x)/d := by
    apply (Int.le_ediv_iff_mul_le hd).mpr
    grind only
  have hi : k*(n+x)/d < k*n/d + 1 + (8-p) + 8*q := by
    apply (Int.ediv_lt_iff_lt_mul hd).mpr
    grind only
  unfold label
  omega

private theorem distinct {d k x : Int} (hd : 0 < d) (hs : Safe d k x 1) (n : Int) :
    label d k n ≠ label d k (n+x) := by
  have := apart hd hs n
  omega

private theorem build {a b d k : Int} (hd : 0 < d)
    (ha : Safe d k a 2) (hb : Safe d k b 2)
    (haa : Safe d k (a+a) 1) (hbb : Safe d k (b+b) 1)
    (hab : Safe d k (a+b) 1) (hba : Safe d k (b-a) 1) :
    Valid a b 7 (label d k) := by
  refine fun n => ⟨?_, apart hd ha n, apart hd hb n, ?_, ?_, ?_, ?_⟩
  · unfold label
    omega
  · simpa only [Int.add_assoc] using distinct hd haa n
  · simpa only [Int.add_assoc] using distinct hd hbb n
  · simpa only [Int.add_assoc] using distinct hd hab n
  · have h : (n+a) + (b-a) = n+b := by omega
    simpa only [h] using distinct hd hba (n+a)

/-- For b ≥ 16 the choice k/(2b) realizes the steps 7/2 and a point
of [2, 5/2], modulo eight. The latter interval spans a full residue
system modulo 16 after rescaling. -/
private theorem large {a b : Int} (hb : 16 ≤ b) (hg : Int.gcd a b = 1) :
    ∃ d k : Int, 0 < d ∧ d ≤ 2*b ∧ Valid a b 7 (Seven.label d k) := by
  obtain ⟨u, v, h⟩ := bezout hg
  let z := (7*a-4*b)/16
  let k := 7 - 16*z*u
  let i := z*v
  let j := -(z*u)
  have ex : k*a - i * (8*(2*b)) = 7*a - 16*z := by
    dsimp [k, i]
    have t := congrArg (fun w => (16*z)*w) h
    grind only
  have ey : k*b - j * (8*(2*b)) = 7*b := by
    dsimp [k, j]
    grind only
  have r : 4*b ≤ 7*a - 16*z ∧ 7*a - 16*z ≤ 5*b := by
    unfold z
    omega
  refine ⟨2*b, k, by omega, by omega, ?_⟩
  apply build (a:=a) (b:=b) (d:=2*b) (k:=k) (by omega)
  · exact ⟨i, by omega, by omega⟩
  · exact ⟨j, by omega, by omega⟩
  · refine ⟨i+i, ?_⟩
    rw [Int.mul_add k a a, Int.add_mul]
    omega
  · refine ⟨j+j, ?_⟩
    rw [Int.mul_add k b b, Int.add_mul]
    omega
  · refine ⟨i+j, ?_⟩
    rw [Int.mul_add k a b, Int.add_mul]
    omega
  · refine ⟨j-i, ?_⟩
    rw [Int.mul_sub k b a, Int.sub_mul j i]
    omega

/-- Row b, column a encodes one slope as 10*k + d.
Unused entries are zero. -/
private def table : Array Nat :=
  #[
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,  31,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,  72,  11,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,  72,   0,  32,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,  52,  11,  23,  52,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0,  31,   0,   0,   0,  11,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0, 227,  31,  32,  12,  12,  31,   0,   0,   0,   0,   0,   0,   0,   0,   0,
      0, 134,   0, 154,   0,  94,   0, 114,   0,   0,   0,   0,   0,   0,   0,   0,
      0, 103,  31,   0,  12,  12,   0,  23,  54,   0,   0,   0,   0,   0,   0,   0,
      0,  31,   0,  11,   0,   0,   0,  31,   0,  31,   0,   0,   0,   0,   0,   0,
      0,  52,  11, 103,  52,  76,  11,  12,  74,  12,  11,   0,   0,   0,   0,   0,
      0,  72,   0,   0,   0,  52,   0,  12,   0,   0,   0,  52,   0,   0,   0,   0,
      0,  72,  11, 103,  32, 167,  11,  32,  14,  32,  11, 197,  32,   0,   0,   0,
      0,  31,   0,  11,   0,  11,   0,   0,   0,  31,   0,  11,   0,  11,   0,   0,
      0, 103,  31,   0,  72,   0,   0,  23,  34,   0,   0,  52,   0,  72,  31,   0]

private def test (d k x p : Int) : Bool :=
  decide (p*d ≤ (k*x) % (8*d) ∧ (k*x) % (8*d) ≤ (8-p)*d)

private theorem test_safe {d k x p : Int} (ht : test d k x p) : Safe d k x p := by
  unfold test at ht
  have h := of_decide_eq_true ht
  rw [Int.emod_def, Int.mul_comm (8*d)] at h
  exact ⟨k*x / (8*d), h⟩

private def checks (a b d k : Int) : Prop :=
  0 < d ∧ d ≤ 2*b ∧ test d k a 2 ∧ test d k b 2 ∧ test d k (a+a) 1 ∧
    test d k (b+b) 1 ∧ test d k (a+b) 1 ∧ test d k (b-a) 1

private instance (a b d k : Int) : Decidable (checks a b d k) := by
  unfold checks
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem certified : ∀ x y : Fin 16,
    0 < (x : Int) → (x : Int) < (y : Int) → Int.gcd x y = 1 →
      let s := table[y.val*16 + x.val]?.getD 0
      checks x y (s%10 : Nat) (s/10 : Nat) := by
  decide +kernel

private theorem small {a b : Int} (ha : 0 < a) (hab : a < b)
    (hg : Int.gcd a b = 1) (hb : b < 16) : ∃ d k : Int, 0 < d ∧ d ≤ 2*b ∧ Valid a b 7 (Seven.label d k) := by
  let x : Fin 16 := ⟨a.toNat, by omega⟩
  let y : Fin 16 := ⟨b.toNat, by omega⟩
  have hx : (x : Int) = a := by change (a.toNat : Int) = a; omega
  have hy : (y : Int) = b := by change (b.toNat : Int) = b; omega
  have h := certified x y
  rw [hx, hy] at h
  obtain ⟨hd, hdb, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h ha hab hg
  exact ⟨_, _, hd, hdb, build hd (test_safe h₁) (test_safe h₂) (test_safe h₃)
    (test_safe h₄) (test_safe h₅) (test_safe h₆)⟩

end Seven

theorem roundedSeven {a b : Int} (ha : 0 < a) (hab : a < b) (hg : Int.gcd a b = 1) :
    ∃ d k : Int, 0 < d ∧ d ≤ 2*b ∧ Valid a b 7 (Seven.label d k) := by
  by_cases hb : 16 ≤ b
  · exact Seven.large hb hg
  · exact Seven.small ha hab hg (by omega)

theorem upperSeven {a b : Int} (ha : 0 < a) (hab : a < b) (hg : Int.gcd a b = 1) :
    ∃ f, Valid a b 7 f := by
  obtain ⟨_,_,_,_,hf⟩ := roundedSeven ha hab hg
  exact ⟨_, hf⟩

end Radio
