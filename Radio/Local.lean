import Radio.Tables

namespace Radio

def Cross (c a b d e : Int) : Prop :=
  Gap c a ∧ Gap c b ∧ Gap c d ∧ Gap c e ∧
  a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e

/-- The four arms are east, north, west and south. -/
def Grid (f : Int → Int → Int) : Prop :=
  (∀ i j, 0 ≤ f i j ∧ f i j ≤ 6) ∧
  ∀ i j, Cross (f i j) (f (i+1) j) (f i (j+1)) (f (i-1) j) (f i (j-1))

namespace Local

theorem use7 {p : Nat → Bool} (h : all7 p) {n : Nat} (hn : n ≤ 6) : p n := by
  simp only [all7, Bool.and_eq_true] at h
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with h'|h'|h'|h'|h'|h'|h' <;> subst n <;> grind only

def AtFrame (g : Int → Int → Nat) (r : Rel) (i j : Int) : Prop :=
  frame r (g i j) (g (i+1) j) (g i (j+1)) (g (i-1) j) (g i (j-1))

theorem startAt {f : Int → Int → Int} (bound : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 6)
    (i j : Int) (hc : Cross (f i j) (f (i+1) j) (f i (j+1)) (f (i-1) j) (f i (j-1))) :
    AtFrame (fun x y => (f x y).toNat) base i j := by
  unfold AtFrame
  have hc' := bound i j
  have ha := bound (i+1) j
  have hb := bound i (j+1)
  have hd := bound (i-1) j
  have he := bound i (j-1)
  simp only [frame, base, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne]
  unfold Cross Gap at hc
  repeat' apply And.intro
  all_goals omega

variable {g : Int → Int → Nat} {r s : Rel}

private theorem extendAt (bound : ∀ i j, g i j ≤ 6) (i j : Int)
    (h : ∀ x y : Int, (x-i).natAbs + (y-j).natAbs ≤ 1 → AtFrame g r x y) {p : Nat → Bool}
    (test : extension r (g i j) (g (i+1) j) (g i (j+1)) (g (i-1) j) (g i (j-1)) p) :
    p (g (i+1) (j+1)) := by
  have ha := h (i+1) j (by omega)
  have hb := h i (j+1) (by omega)
  have hd := h (i-1) j (by omega)
  have he := h i (j-1) (by omega)
  simp only [AtFrame, frame, Bool.and_eq_true, Int.add_sub_cancel, Int.sub_add_cancel] at ha hb hd he
  have t := use7 test (bound (i+1) (j+1))
  simp only [Bool.or_eq_true] at t
  rcases t with hp | t
  · exact hp
  have t := use7 t (bound (i-1) (j+1))
  simp only [hb.2, Bool.not_true, Bool.false_or] at t
  have t := use7 t (bound (i-1) (j-1))
  simp only [hd.1.1.1, Bool.not_true, Bool.false_or] at t
  have t := use7 t (bound (i+1) (j-1))
  simp only [he.1.1.2, ha.1.2, Bool.not_true, Bool.false_or, Bool.false_eq_true] at t

theorem stepAt (bound : ∀ i j, g i j ≤ 6) (pass : transition r s) (i j : Int)
    (h : ∀ x y : Int, (x-i).natAbs + (y-j).natAbs ≤ 1 → AtFrame g r x y) :
    AtFrame g s i j := by
  have t := use7 (use7 (use7 (use7 (use7 pass (bound i j))
    (bound (i+1) j)) (bound i (j+1))) (bound (i-1) j)) (bound i (j-1))
  have hc := h i j (by omega)
  unfold AtFrame at hc
  simp only [hc, Bool.not_true, Bool.false_or, Bool.or_eq_true] at t
  rcases t with hp | t
  · exact hp
  · have bad := extendAt bound i j h t
    contradiction

end Local

open Local

/-- All three modular second differences vanish. -/
theorem localLaw {f : Int → Int → Int} (h : Grid f) (i j : Int) :
    (f (i+1) j + f (i-1) j) % 7 = (f i j + f i j) % 7 ∧
    (f i (j+1) + f i (j-1)) % 7 = (f i j + f i j) % 7 ∧
    (f i j + f (i+1) (j+1)) % 7 = (f (i+1) j + f i (j+1)) % 7 ∧
    2 ≤ (f (i+1) j - f i j) % 7 ∧ (f (i+1) j - f i j) % 7 ≤ 5 ∧
    2 ≤ (f i (j+1) - f i j) % 7 ∧ (f i (j+1) - f i j) % 7 ≤ 5 := by
  let g := fun i j => (f i j).toNat
  have bound (x y) : g x y ≤ 6 := by have := h.1 x y; unfold g; omega
  have step {r s : Rel} (h : ∀ i j, AtFrame g r i j) (pass : transition r s) :
      ∀ i j, AtFrame g s i j := fun i j => stepAt bound pass i j (fun x y _ => h x y)
  have h₀ := fun i j => startAt h.1 i j (h.2 i j)
  have h₃ := step (step (step h₀ pass1) pass2) pass3
  have hc := h₃ i j
  unfold AtFrame at hc
  have t := use7 (use7 (use7 (use7 (use7 pass4 (bound i j))
    (bound (i+1) j)) (bound i (j+1))) (bound (i-1) j)) (bound i (j-1))
  simp only [hc, Bool.not_true, Bool.false_or] at t
  have u := extendAt bound i j (fun x y _ => h₃ x y) t
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, g] at u
  have h0 := h.1 i j
  have h1 := h.1 (i+1) j
  have h2 := h.1 i (j+1)
  have h3 := h.1 (i-1) j
  have h4 := h.1 i (j-1)
  have h5 := h.1 (i+1) (j+1)
  have aux (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b ∧ b ≤ 6)
      (lo : 2 ≤ (a.toNat + 7 - b.toNat) % 7) (hi : (a.toNat + 7 - b.toNat) % 7 ≤ 5) :
      2 ≤ (a - b) % 7 ∧ (a - b) % 7 ≤ 5 := by
    have t : ((a.toNat + 7 - b.toNat : Nat) : Int) = a - b + 7 := by omega
    have t' := congrArg (fun x => x % 7) t
    simp only [Int.add_emod_right] at t'
    omega
  obtain ⟨⟨⟨⟨he, ax⟩, bx⟩, ay⟩, by'⟩ := u
  have hx := aux _ _ h1.1 h0 ax bx
  have hy := aux _ _ h2.1 h0 ay by'
  exact ⟨by omega, by omega, by omega, hx.1, hx.2, hy⟩

end Radio
