import Std

namespace Radio

def Gap (x y : Int) : Prop := x + 2 ≤ y ∨ y + 2 ≤ x

def Valid (a b k : Int) (f : Int → Int) : Prop :=
  ∀ n : Int, (0 ≤ f n ∧ f n ≤ k) ∧ Gap (f n) (f (n+a)) ∧ Gap (f n) (f (n+b)) ∧
    f n ≠ f (n+a+a) ∧ f n ≠ f (n+b+b) ∧ f n ≠ f (n+a+b) ∧ f (n+a) ≠ f (n+b)

def Good (a b : Int) : Prop :=
  a % 7 ≠ 0 ∧ b % 7 ≠ 0 ∧ (a-b) % 7 ≠ 0 ∧ (a+b) % 7 ≠ 0

end Radio
