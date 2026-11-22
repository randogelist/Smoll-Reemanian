import SmollReemanian.StrongPNTShiftedTaylor

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- Exact analyticity contract for every shifted derivative. -/
example (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n actualLogDerivative)
      (Metric.ball (1 : ℂ) (165 / 4 : ℝ)) :=
  actualLogDerivative_iteratedDeriv_analyticOnNhd_ball_one n

/-- Exact native Taylor-series contract from one to zero. -/
example (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n) actualLogDerivative (1 : ℂ)))
      (iteratedDeriv n actualLogDerivative 0) :=
  actualLogDerivative_shiftedTaylor_hasSum n

end SmollReemanian
