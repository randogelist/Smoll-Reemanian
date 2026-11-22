import SmollReemanian.StrongPNTShiftedZeroFree

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- Exact W9 theta-zero norm exclusion. -/
example {z : ℂ} (hz : AWPIRH.theta z = 0) :
    (169 / 4 : ℝ) < ‖z‖ :=
  theta_zero_norm_gt_169_div_four hz

/-- Exact shifted theta-zero distance exclusion. -/
example {z : ℂ} (hz : AWPIRH.theta z = 0) :
    (165 / 4 : ℝ) < dist z (1 : ℂ) :=
  theta_zero_dist_one_gt_165_div_four hz

/-- Exact nonvanishing contract on the closed shifted disk. -/
example {z : ℂ} (hz : dist z (1 : ℂ) ≤ (165 / 4 : ℝ)) :
    AWPIRH.theta z ≠ 0 :=
  theta_ne_zero_of_dist_one_le hz

/-- Exact pointwise analyticity contract for the actual logarithmic derivative. -/
example {z : ℂ} (hz : dist z (1 : ℂ) < (165 / 4 : ℝ)) :
    AnalyticAt ℂ actualLogDerivative z :=
  actualLogDerivative_analyticAt_of_dist_one_lt hz

/-- Exact analytic disk used by the shifted prime route. -/
example :
    AnalyticOnNhd ℂ actualLogDerivative
      (Metric.ball (1 : ℂ) (165 / 4 : ℝ)) :=
  actualLogDerivative_analyticOnNhd_ball_one

/-- Exact radius-two differentiability contract for Taylor transport from one
to zero. -/
example :
    DifferentiableOn ℂ actualLogDerivative
      (Metric.closedBall (1 : ℂ) 2) :=
  actualLogDerivative_differentiableOn_closedBall_one_two

end SmollReemanian
