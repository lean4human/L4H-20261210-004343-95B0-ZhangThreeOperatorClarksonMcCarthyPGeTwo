import Mathlib

open Matrix
open scoped BigOperators

/-- The sum of the p-th powers of the singular values of a complex matrix. -/
noncomputable def ZhangThreeOperatorClarkson.schattenPower {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (p : ℝ) : ℝ :=
  ∑ i : Fin n, (Real.sqrt ((isHermitian_mul_conjTranspose_self Aᴴ).eigenvalues i)) ^ p

/-- Conjecture 2.3 for finite complex square matrices and real p at least two. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∀ (n : ℕ) (a b c : Matrix (Fin n) (Fin n) ℂ),
    ZhangThreeOperatorClarkson.schattenPower (a + b + c) p +
      ZhangThreeOperatorClarkson.schattenPower a p +
      ZhangThreeOperatorClarkson.schattenPower b p +
      ZhangThreeOperatorClarkson.schattenPower c p ≤
    ((3 : ℝ) ^ (p - 1) + 1) / (2 : ℝ) ^ p *
      (ZhangThreeOperatorClarkson.schattenPower (a + b) p +
        ZhangThreeOperatorClarkson.schattenPower (b + c) p +
        ZhangThreeOperatorClarkson.schattenPower (c + a) p)
