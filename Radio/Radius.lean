import Radio.Grid

namespace Radio
open Local

/-- Only values on the closed diamond matter. Distances are Manhattan distances. -/
def Patch (r : Nat) (f : Int → Int → Int) : Prop :=
  (∀ i j : Int, i.natAbs + j.natAbs ≤ r → 0 ≤ f i j ∧ f i j ≤ 6) ∧
  ∀ i j x y : Int, i.natAbs + j.natAbs ≤ r → x.natAbs + y.natAbs ≤ r →
    ((i-x).natAbs + (j-y).natAbs = 1 → Gap (f i j) (f x y)) ∧
    ((i-x).natAbs + (j-y).natAbs = 2 → f i j ≠ f x y)

def Balanced (f : Int → Int → Int) : Prop :=
  (f 1 0 + f (-1) 0) % 7 = (f 0 0 + f 0 0) % 7 ∧
  (f 0 1 + f 0 (-1)) % 7 = (f 0 0 + f 0 0) % 7

private theorem inner {f : Int → Int → Int} (h : Patch 4 f)
    (i j : Int) (hh : i.natAbs + j.natAbs ≤ 3) :
    Cross (f i j) (f (i+1) j) (f i (j+1)) (f (i-1) j) (f i (j-1)) := by
  have gap (x y : Int) (hx : x.natAbs + y.natAbs ≤ 4)
      (he : (i-x).natAbs + (j-y).natAbs = 1) := (h.2 i j x y (by omega) hx).1 he
  have ne (x y u v : Int) (hx : x.natAbs + y.natAbs ≤ 4)
      (hu : u.natAbs + v.natAbs ≤ 4) (he : (x-u).natAbs + (y-v).natAbs = 2) :=
    (h.2 x y u v hx hu).2 he
  unfold Cross
  repeat' apply And.intro
  all_goals first | apply gap | apply ne
  all_goals omega

set_option maxHeartbeats 2000000 in
private theorem cert :
    (all7 fun c => all7 fun a => all7 fun b => all7 fun d => all7 fun e =>
      !(frame r3 c a b d e) ||
        (((a+d)%7 == (c+c)%7) && ((b+e)%7 == (c+c)%7))) = true := by
  decide +kernel

theorem radiusFour {f : Int → Int → Int} (h : Patch 4 f) : Balanced f := by
  let F := fun i j => f i j % 7
  have b (i j : Int) : 0 ≤ F i j ∧ F i j ≤ 6 := by unfold F; omega
  have e (i j : Int) (hv : i.natAbs + j.natAbs ≤ 4) : F i j = f i j := by
    have := h.1 i j hv
    exact Int.emod_eq_of_lt this.1 (by omega)
  let g := fun i j => (F i j).toNat
  have bound (i j) : g i j ≤ 6 := by have := b i j; unfold g; omega
  have h0 (i j : Int) (hh : i.natAbs + j.natAbs ≤ 3) : AtFrame g base i j := by
    apply startAt b
    rw [e i j (by omega), e (i+1) j (by omega), e i (j+1) (by omega),
      e (i-1) j (by omega), e i (j-1) (by omega)]
    exact inner h i j hh
  have h1 (i j : Int) (hh : i.natAbs + j.natAbs ≤ 2) : AtFrame g r1 i j :=
    stepAt bound pass1 i j (fun x y _ => h0 x y (by omega))
  have h2 (i j : Int) (hh : i.natAbs + j.natAbs ≤ 1) : AtFrame g r2 i j :=
    stepAt bound pass2 i j (fun x y _ => h1 x y (by omega))
  have h3 : AtFrame g r3 0 0 := stepAt bound pass3 0 0 (fun x y _ => h2 x y (by omega))
  have t := use7 (use7 (use7 (use7 (use7 cert (bound 0 0)) (bound 1 0))
    (bound 0 1)) (bound (-1) 0)) (bound 0 (-1))
  change frame r3 (g 0 0) (g 1 0) (g 0 1) (g (-1) 0) (g 0 (-1)) = true at h3
  simp only [h3, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at t
  have ge (i j : Int) (hv : i.natAbs + j.natAbs ≤ 4) : (g i j : Int) = f i j := by
    have := h.1 i j hv
    unfold g
    rw [e i j hv]
    omega
  unfold Balanced
  rw [← ge 1 0 (by decide), ← ge (-1) 0 (by decide), ← ge 0 1 (by decide),
      ← ge 0 (-1) (by decide), ← ge 0 0 (by decide)]
  omega

def counter : Int → Int → Int := fun i j =>
  (#[
      0, 0, 0, 6, 0, 0, 0,
      0, 0, 0, 4, 1, 0, 0,
      0, 1, 5, 2, 6, 3, 0,
      0, 6, 3, 0, 4, 1, 6,
      0, 4, 1, 6, 2, 5, 0,
      0, 0, 5, 3, 0, 0, 0,
      0, 0, 0, 1, 0, 0, 0 ] : Array Int)[(i+3).toNat * 7 + (j+3).toNat]?.getD 0

private def coord (x : Fin 7) : Int := (x.val : Int) - 3

set_option maxHeartbeats 2000000 in
private theorem witness : ∀ a b c d : Fin 7,
    let i := coord a
    let j := coord b
    let x := coord c
    let y := coord d
    i.natAbs + j.natAbs ≤ 3 → x.natAbs + y.natAbs ≤ 3 →
      (0 ≤ counter i j ∧ counter i j ≤ 6) ∧
      ((i-x).natAbs + (j-y).natAbs = 1 → Gap (counter i j) (counter x y)) ∧
      ((i-x).natAbs + (j-y).natAbs = 2 → counter i j ≠ counter x y) := by
  unfold Gap
  decide +kernel

theorem radiusThree : Patch 3 counter ∧ ¬Balanced counter := by
  have get (i : Int) (h : i.natAbs ≤ 3) : ∃ a, coord a = i := by
    refine ⟨⟨(i+3).toNat, by omega⟩, ?_⟩
    unfold coord
    simp
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    obtain ⟨a,rfl⟩ := get i (by omega)
    obtain ⟨b,rfl⟩ := get j (by omega)
    exact (witness a b a b h h).1
  · intro i j x y h₁ h₂
    obtain ⟨a,rfl⟩ := get i (by omega)
    obtain ⟨b,rfl⟩ := get j (by omega)
    obtain ⟨c,rfl⟩ := get x (by omega)
    obtain ⟨d,rfl⟩ := get y (by omega)
    exact (witness a b c d h₁ h₂).2
  · unfold Balanced
    decide +kernel

end Radio
