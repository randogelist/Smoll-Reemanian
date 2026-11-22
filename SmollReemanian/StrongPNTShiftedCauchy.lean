import SmollReemanian.StrongPNTShiftedTaylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative Cauchy control of the shifted Taylor coefficients

W9 gives analyticity of every iterated derivative of the literal theta
logarithmic derivative on the large ball centered at `z = 1`.  On the
smaller radius-two ball, any certified boundary norm `C` therefore gives an
explicit geometric bound for every shifted Taylor coefficient.

The boundary norm itself is deliberately visible.  This module does not
construct a rational boundary certificate, a Bernstein contraction, a packet
schedule, or an RH witness.  Authorized source-matched external CI only.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- Every center derivative is differentiable on the radius-two ball and
continuous on its closure. -/
theorem actualLogDerivative_iteratedDeriv_diffContOnCl_ball_one_two
    (n : ℕ) :
    DiffContOnCl ℂ (iteratedDeriv n actualLogDerivative)
      (Metric.ball (1 : ℂ) 2) := by
  apply
    (actualLogDerivative_iteratedDeriv_analyticOnNhd_ball_one n).differentiableOn.diffContOnCl_ball
  exact Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 165 / 4)

/-- Cauchy's estimate for the derivative order used by the shifted Taylor
series. -/
theorem actualLogDerivative_shiftedDerivative_norm_le
    (n m : ℕ) (C : ℝ)
    (hC : ∀ z ∈ Metric.sphere (1 : ℂ) 2,
      ‖iteratedDeriv n actualLogDerivative z‖ ≤ C) :
    ‖iteratedDeriv (m + n) actualLogDerivative (1 : ℂ)‖ ≤
      m.factorial * C / (2 : ℝ) ^ m := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (f := iteratedDeriv n actualLogDerivative)
    m (by norm_num : (0 : ℝ) < 2)
    (actualLogDerivative_iteratedDeriv_diffContOnCl_ball_one_two n) hC
  simpa only [iteratedDeriv_iteratedDeriv_actualLogDerivative] using h

/-- A radius-two boundary norm gives a geometric majorant for each normalized
shifted Taylor coefficient. -/
theorem actualLogDerivative_shiftedTaylorTerm_norm_le
    (n m : ℕ) (C : ℝ)
    (hC : ∀ z ∈ Metric.sphere (1 : ℂ) 2,
      ‖iteratedDeriv n actualLogDerivative z‖ ≤ C) :
    ‖(m.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ m *
          iteratedDeriv (m + n) actualLogDerivative (1 : ℂ))‖ ≤
      C / (2 : ℝ) ^ m := by
  have hderiv := actualLogDerivative_shiftedDerivative_norm_le n m C hC
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  calc
    ‖(m.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ m *
          iteratedDeriv (m + n) actualLogDerivative (1 : ℂ))‖ =
      ((m.factorial : ℝ)⁻¹) *
        ‖iteratedDeriv (m + n) actualLogDerivative (1 : ℂ)‖ := by
          simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
            norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ((m.factorial : ℝ)⁻¹) *
        ((m.factorial : ℝ) * C / (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hderiv (by positivity)
    _ = C / (2 : ℝ) ^ m := by
      field_simp [ne_of_gt hfac]

end SmollReemanian
