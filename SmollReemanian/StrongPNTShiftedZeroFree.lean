import SmollReemanian.StrongPNTShiftedAnchor
import W9Certificate.Imported.AnchorHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# W9 zero-free disk around the shifted prime anchor

The W9 analytic anchor proves that every actual xi zero has imaginary height
strictly larger than `13 / 2`.  Squaring the centered zero coordinate therefore
places every actual theta zero outside norm `169 / 4`, hence outside the ball
of radius `165 / 4` around `z = 1`.

This gives a large analytic disk for the literal logarithmic derivative
`theta' / theta`, containing both the prime-side anchor `z = 1` and the moment
center `z = 0`.  It does not yet identify the Taylor coefficients with a
finite prime sum or prove a strong-PNT remainder estimate.

No local Lean or Lake execution was performed. External CI is the only
compiler and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- Every literal theta zero lies outside the norm-`169/4` disk. -/
theorem theta_zero_norm_gt_169_div_four {z : ℂ}
    (hz : AWPIRH.theta z = 0) :
    (169 / 4 : ℝ) < ‖z‖ := by
  let w : ℂ := Complex.sqrt z
  have hsq : w ^ 2 = z := by
    dsimp [w]
    exact AWPIRH.complex_sqrt_sq z
  have hxi : AWPIRH.xi ((1 / 2 : ℂ) + w) = 0 := by
    simpa [AWPIRH.theta, AWPIRH.centeredXi, w] using hz
  have hheight :=
    AngularMaster.actual_xi_zero_thirteen_halves_lt_abs_im hxi
  have hheight' : (13 / 2 : ℝ) < |w.im| := by
    simpa using hheight
  have hwnorm : (13 / 2 : ℝ) < ‖w‖ :=
    hheight'.trans_le (Complex.abs_im_le_norm w)
  have hsquare : (13 / 2 : ℝ) ^ 2 < ‖w‖ ^ 2 := by
    simpa only [pow_two] using
      mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 13 / 2) hwnorm
  calc
    (169 / 4 : ℝ) = (13 / 2 : ℝ) ^ 2 := by norm_num
    _ < ‖w‖ ^ 2 := hsquare
    _ = ‖w ^ 2‖ := by rw [norm_pow]
    _ = ‖z‖ := by rw [hsq]

/-- Every literal theta zero is farther than `165/4` from the shifted point one. -/
theorem theta_zero_dist_one_gt_165_div_four {z : ℂ}
    (hz : AWPIRH.theta z = 0) :
    (165 / 4 : ℝ) < dist z (1 : ℂ) := by
  have hnorm := theta_zero_norm_gt_169_div_four hz
  have hreverse : ‖z‖ - ‖(1 : ℂ)‖ ≤ ‖z - (1 : ℂ)‖ :=
    norm_sub_norm_le z (1 : ℂ)
  have hstrict : (165 / 4 : ℝ) < ‖z - (1 : ℂ)‖ := by
    rw [norm_one] at hreverse
    linarith
  simpa only [dist_eq_norm] using hstrict

/-- Theta has no zero on the closed shifted disk of radius `165/4`. -/
theorem theta_ne_zero_of_dist_one_le {z : ℂ}
    (hz : dist z (1 : ℂ) ≤ (165 / 4 : ℝ)) :
    AWPIRH.theta z ≠ 0 := by
  intro hzero
  exact (not_lt_of_ge hz) (theta_zero_dist_one_gt_165_div_four hzero)

/-- The literal theta logarithmic derivative is analytic throughout the open
shifted disk. -/
theorem actualLogDerivative_analyticAt_of_dist_one_lt {z : ℂ}
    (hz : dist z (1 : ℂ) < (165 / 4 : ℝ)) :
    AnalyticAt ℂ actualLogDerivative z := by
  have htheta : AnalyticAt ℂ AWPIRH.theta z := AWPIRH.theta_analyticAt z
  have hquot := htheta.deriv.div htheta
    (theta_ne_zero_of_dist_one_le hz.le)
  change AnalyticAt ℂ (deriv AWPIRH.theta / AWPIRH.theta) z
  exact hquot

/-- Analyticity on the full W9-shifted open disk. -/
theorem actualLogDerivative_analyticOnNhd_ball_one :
    AnalyticOnNhd ℂ actualLogDerivative
      (Metric.ball (1 : ℂ) (165 / 4 : ℝ)) := by
  intro z hz
  exact actualLogDerivative_analyticAt_of_dist_one_lt
    (Metric.mem_ball.mp hz)

/-- A closed radius-two disk is available for a Taylor expansion from `z = 1`
to the moment center `z = 0`. -/
theorem actualLogDerivative_differentiableOn_closedBall_one_two :
    DifferentiableOn ℂ actualLogDerivative
      (Metric.closedBall (1 : ℂ) 2) := by
  intro z hz
  have hdist : dist z (1 : ℂ) < (165 / 4 : ℝ) :=
    lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by norm_num)
  exact
    (actualLogDerivative_analyticAt_of_dist_one_lt hdist).differentiableAt.differentiableWithinAt

end SmollReemanian
