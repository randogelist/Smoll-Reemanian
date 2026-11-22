import SmollReemanian.GridCalibration
import SmollReemanian.PositiveRealization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# A finite Bernstein-prefix obstruction to positive moment realization

This abstract sequence is the degree-nine hypergeometric example with four
successes among nine positions. Its Bernstein rows through degree nine are
nonnegative, but its variance is negative. It is not the actual xi/zeta
sequence and is not a counterexample to any assertion about those actual
moments. It proves that finite-row positivity alone is insufficient.
-/

noncomputable section

open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Falling-factorial moments `(4)_n / (9)_n` through degree nine, extended by zero. -/
def hypergeomNine : ℕ → ℝ
  | 0 => 1
  | 1 => 4 / 9
  | 2 => 1 / 6
  | 3 => 1 / 21
  | 4 => 1 / 126
  | _ => 0

@[simp] theorem hypergeomNine_zero : hypergeomNine 0 = 1 := rfl

/-- The entire degree-nine row is the point mass at its fourth position. -/
theorem hypergeomNine_row_nine (j : ℕ) (hj : j ≤ 9) :
    bernsteinWeight hypergeomNine 9 j = if j = 4 then 1 else 0 := by
  interval_cases j <;>
    norm_num [bernsteinWeight, hypergeomNine, Nat.choose, Finset.sum_range_succ]

/-- Every row through degree nine is nonnegative; this is a finite exact proof. -/
theorem hypergeomNine_rows_nonneg (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N) :
    0 ≤ bernsteinWeight hypergeomNine N j := by
  interval_cases N <;> interval_cases j <;>
    norm_num [bernsteinWeight, hypergeomNine, Nat.choose, Finset.sum_range_succ]

theorem hypergeomNine_rows_variation_one (N : ℕ) (hN : N ≤ 9) :
    rowVariation hypergeomNine N = 1 := by
  apply (rowVariation_eq_one_iff hypergeomNine hypergeomNine_zero N).mpr
  intro j hj
  exact hypergeomNine_rows_nonneg N j hN (by
    have := Finset.mem_range.mp hj
    omega)

/-- The prescribed second moment violates the elementary variance inequality. -/
theorem hypergeomNine_negative_variance :
    hypergeomNine 2 - (hypergeomNine 1) ^ 2 = (-5 / 162 : ℝ) := by
  norm_num [hypergeomNine]

/-- A concrete square has negative value under the prescribed moment functional. -/
theorem hypergeomNine_negative_square :
    momentFunctional hypergeomNine
      ((Polynomial.X - Polynomial.C (4 / 9 : ℝ)) ^ 2) = (-5 / 162 : ℝ) := by
  have hpoly : (Polynomial.X - Polynomial.C (4 / 9 : ℝ)) ^ 2 =
      Polynomial.monomial 2 (1 : ℝ) +
        Polynomial.monomial 1 (-8 / 9 : ℝ) +
        Polynomial.monomial 0 (16 / 81 : ℝ) := by
    have hc1 : Polynomial.C (-8 / 9 : ℝ) =
        -(2 : Polynomial ℝ) * Polynomial.C (4 / 9 : ℝ) := by
      calc
        Polynomial.C (-8 / 9 : ℝ) =
            Polynomial.C ((-2 : ℝ) * (4 / 9 : ℝ)) := by
              congr 1
              norm_num
        _ = Polynomial.C (-2 : ℝ) * Polynomial.C (4 / 9 : ℝ) :=
          Polynomial.C_mul
        _ = -(2 : Polynomial ℝ) * Polynomial.C (4 / 9 : ℝ) := by
          rw [Polynomial.C_neg, Polynomial.C_eq_natCast]
    have hc2 : Polynomial.C (16 / 81 : ℝ) =
        Polynomial.C (4 / 9 : ℝ) ^ 2 := by
      rw [show (16 / 81 : ℝ) = (4 / 9 : ℝ) ^ 2 by norm_num]
      simp
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one]
    rw [hc1, hc2]
    ring
  rw [hpoly]
  simp only [map_add, momentFunctional_monomial]
  norm_num [hypergeomNine]

/-- No positive probability measure can reproduce this sequence's moments. -/
theorem hypergeomNine_no_positiveRealization :
    ¬ Nonempty (PositiveRealization hypergeomNine) := by
  rintro ⟨R⟩
  have h := PositiveRealization.mean_square_le_second R
  norm_num [hypergeomNine] at h

/-- Finite Bernstein-row positivity does not imply a global positive realization. -/
theorem finite_prefix_does_not_imply_positiveRealization :
    ¬ (∀ u : ℕ → ℝ, u 0 = 1 →
      (∀ N j : ℕ, N ≤ 9 → j ≤ N → 0 ≤ bernsteinWeight u N j) →
      Nonempty (PositiveRealization u)) := by
  intro h
  exact hypergeomNine_no_positiveRealization
    (h hypergeomNine hypergeomNine_zero hypergeomNine_rows_nonneg)

end SmollReemanian
