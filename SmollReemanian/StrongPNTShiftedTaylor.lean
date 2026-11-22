import SmollReemanian.StrongPNTShiftedZeroFree
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.NormNum

/-!
# Exact Taylor transport from the shifted prime anchor

The W9 zero-free disk makes the literal logarithmic derivative analytic on a
large ball centered at `z = 1`.  Mathlib's Taylor theorem therefore transports
all center derivatives at `z = 0` to an exact convergent series of derivatives
at `z = 1`, where the von-Mangoldt Dirichlet series is available.

This file contains no truncation estimate and no prime-tail certificate.  Those
remain the next arithmetic obligations.

No local Lean or Lake execution was performed. External CI is the only
compiler and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- Every iterated derivative of the literal logarithmic derivative is analytic
on the W9 shifted disk. -/
theorem actualLogDerivative_iteratedDeriv_analyticOnNhd_ball_one
    (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n actualLogDerivative)
      (Metric.ball (1 : ℂ) (165 / 4 : ℝ)) := by
  simpa only [iteratedDeriv_eq_iterate] using
    actualLogDerivative_analyticOnNhd_ball_one.iterated_deriv n

/-- Radius two is enough to transport the expansion point from one to zero. -/
theorem actualLogDerivative_iteratedDeriv_differentiableOn_ball_one_two
    (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n actualLogDerivative)
      (Metric.ball (1 : ℂ) 2) := by
  exact
    (actualLogDerivative_iteratedDeriv_analyticOnNhd_ball_one n).differentiableOn.mono
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 165 / 4))

/-- Exact Taylor transport, retaining Mathlib's native scalar-action form. -/
theorem actualLogDerivative_shiftedTaylor_hasSum_raw (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ • ((0 : ℂ) - (1 : ℂ)) ^ m •
          iteratedDeriv m (iteratedDeriv n actualLogDerivative) (1 : ℂ))
      (iteratedDeriv n actualLogDerivative 0) := by
  have hzero : (0 : ℂ) ∈ Metric.ball (1 : ℂ) (2 : ℝ) := by
    norm_num [Metric.mem_ball, dist_eq_norm]
  exact Complex.hasSum_taylorSeries_on_ball
    (actualLogDerivative_iteratedDeriv_differentiableOn_ball_one_two n) hzero

/-- Iterated differentiation orders add for the literal logarithmic derivative. -/
theorem iteratedDeriv_iteratedDeriv_actualLogDerivative
    (m n : ℕ) (z : ℂ) :
    iteratedDeriv m (iteratedDeriv n actualLogDerivative) z =
      iteratedDeriv (m + n) actualLogDerivative z := by
  simp only [iteratedDeriv_eq_iterate]
  exact congrFun
    (Function.iterate_add_apply
      (deriv : (ℂ → ℂ) → (ℂ → ℂ)) m n actualLogDerivative).symm z

/-- Exact shifted derivative series in ordinary multiplication form. -/
theorem actualLogDerivative_shiftedTaylor_hasSum (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n) actualLogDerivative (1 : ℂ)))
      (iteratedDeriv n actualLogDerivative 0) := by
  simpa only [smul_eq_mul, zero_sub,
    iteratedDeriv_iteratedDeriv_actualLogDerivative] using
    actualLogDerivative_shiftedTaylor_hasSum_raw n

end SmollReemanian
