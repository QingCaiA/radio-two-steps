import Radio.Line
import Radio.Cover
import Radio.Scale
import Radio.Seven

namespace Radio

def Edge (a b n m : Int) : Prop := (n-m).natAbs = a ∨ (n-m).natAbs = b

/-- In an undirected graph, distinct neighbours of a common vertex
are either adjacent or at distance exactly two. -/
theorem graphIff {a b k : Int} (ha : 0 < a) (hab : a < b) (f : Int → Int) :
    Labels (Edge a b) k f ↔ Valid a b k f := by
  constructor
  · rintro ⟨hr,hg,hn⟩ n
    refine ⟨hr n, hg _ _ ?_, hg _ _ ?_, hn (n+a) _ _ ?_ ?_ ?_,
      hn (n+b) _ _ ?_ ?_ ?_, hn (n+a) _ _ ?_ ?_ ?_, hn n _ _ ?_ ?_ ?_⟩
    all_goals try unfold Edge
    all_goals omega
  · intro h
    have arms {n m : Int} (e : Edge a b n m) :
        m = n+a ∨ m = n+b ∨ m = n-a ∨ m = n-b := by unfold Edge at e; omega
    refine ⟨fun v => (h v).1, ?_, ?_⟩
    · intro v w e
      obtain ⟨e₁,e₂,e₃,e₄,_⟩ := crossAt h v
      rcases arms e with rfl|rfl|rfl|rfl <;> assumption
    · intro v w z ew ez hwz
      obtain ⟨_,_,_,_,ab,ad,ae,bd,be,de⟩ := crossAt h v
      rcases arms ew with rfl|rfl|rfl|rfl <;> rcases arms ez with rfl|rfl|rfl|rfl <;>
        first | exact False.elim (hwz rfl) | assumption | exact Ne.symm (by assumption)

def Exact (a b k : Int) : Prop :=
  (∃ f, Labels (Edge a b) k f) ∧ ∀ l f, Labels (Edge a b) l f → k ≤ l

/-- The good residue classes are tested *after* division by the gcd. -/
def ReducedGood (a b : Int) : Prop :=
  Good (a / (Int.gcd a b : Int)) (b / (Int.gcd a b : Int))

theorem exactSpan {a b : Int} (ha : 0 < a) (hab : a < b) :
    (ReducedGood a b ∧ Exact a b 6) ∨ (¬ReducedGood a b ∧ Exact a b 7) := by
  obtain ⟨d,x,y,he,hd,hx,hxy,hg,ea,eb⟩ := primitive ha hab
  have bridge (k : Int) : (∃ f, Labels (Edge a b) k f) ↔ ∃ f, Valid x y k f := by
    have eq : (∃ f, Labels (Edge a b) k f) ↔ ∃ f, Valid a b k f :=
      exists_congr (graphIff ha hab)
    rw [eq, ea, eb]
    exact dilation hd
  have cond : ReducedGood a b ↔ Good x y := by
    unfold ReducedGood
    rw [← he, ea, eb, Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega),
      Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega)]
  by_cases h : Good x y
  · left
    refine ⟨cond.mpr h, (bridge 6).mpr (upperSix h), ?_⟩
    intro k f hf
    obtain ⟨g,hg'⟩ := (bridge k).mp ⟨f,hf⟩
    exact lowerSix hg hg'
  · right
    refine ⟨mt cond.mp h, (bridge 7).mpr (upperSeven hx hxy hg), ?_⟩
    intro k f hf
    obtain ⟨g,hg'⟩ := (bridge k).mp ⟨f,hf⟩
    have lo := lowerSix hg hg'
    by_cases hk : k = 6
    · subst k
      exact False.elim (h (necessary hg hg'))
    omega

end Radio
