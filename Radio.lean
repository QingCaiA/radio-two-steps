import Radio.Cyclic
import Radio.Radius

namespace Radio

private theorem scaledPeriod {x y d k p : Int} {f : Int → Int}
    (hd : 0 < d) (hp : 0 < p) (hb : p ≤ 16*y) (hf : Valid x y k f) (ht : Period p f) :
    ∃ q g, 0 < q ∧ q ≤ 16*(d*y) ∧ Valid (d*x) (d*y) k g ∧ Period q g := by
  refine ⟨d*p, fun n => f (n/d), Int.mul_pos hd hp, ?_, ?_, ?_⟩
  · have e := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ d by omega)
    rw [Int.mul_left_comm d 16 y] at e
    exact e
  · intro n
    simpa only [Int.add_mul_ediv_left _ _ (show d ≠ 0 by omega)] using hf (n/d)
  · intro n
    dsimp only
    rw [Int.add_mul_ediv_left _ _ (show d ≠ 0 by omega), ht]

theorem shortOptimal {a b : Int} (ha : 0 < a) (hab : a < b) :
    ∃ k p f, Exact a b k ∧ 0 < p ∧ p ≤ 16*b ∧ Labels (Edge a b) k f ∧ Period p f := by
  obtain ⟨d,x,y,he,hd,hx,hxy,hg,ea,eb⟩ := primitive ha hab
  rcases exactSpan ha hab with ⟨good,h6⟩ | ⟨_,h7⟩
  · unfold ReducedGood at good
    rw [← he, ea, eb, Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega),
      Int.mul_ediv_cancel_left _ (show d ≠ 0 by omega)] at good
    obtain ⟨m,hm⟩ := linearSix good
    have ht : Period 7 (fun n => m*n % 7) := by
      intro n
      dsimp only
      rw [Int.mul_add, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
    obtain ⟨p,f,hp,hb,hf,ht'⟩ := scaledPeriod hd (by decide : (0:Int) < 7) (by omega) hm ht
    refine ⟨6,p,f,h6,hp,by rwa [eb],(graphIff ha hab f).mpr ?_,ht'⟩
    rwa [ea, eb]
  · obtain ⟨c,m,hc,hy,hf⟩ := roundedSeven hx hxy hg
    have ht : Period (8*c) (Seven.label c m) := by
      intro n
      unfold Seven.label
      rw [Int.mul_add, ← Int.mul_assoc m, Int.add_mul_ediv_right _ _ (show c ≠ 0 by omega),
        Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
    obtain ⟨p,f,hp,hb,hf',ht'⟩ := scaledPeriod hd (by omega : 0 < 8*c) (by omega) hf ht
    refine ⟨7,p,f,h7,hp,by rwa [eb],(graphIff ha hab f).mpr ?_,ht'⟩
    rwa [ea, eb]

end Radio
