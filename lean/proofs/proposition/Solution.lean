-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.Matrix.ZhangThreeOperatorClarksonRefutation

open Matrix
open scoped BigOperators

private theorem zhangSchattenPower_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ZhangThreeOperatorClarkson.schattenPower A p = schattenNorm A p ^ p :=
  (schattenNorm_rpow_eq_sum_singularValues A hp).symm

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Matrix.ZhangThreeOperatorClarksonRefutation.result
  intro p hp n a b c
  have hp' : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp
  simpa only [zhangSchattenPower_eq hp'] using h p hp n a b c
