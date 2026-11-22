import SmollReemanian.StrongPNTZeroScaleHeight
import SmollReemanian.StrongPNTCauchyEnvelope
import SmollReemanian.StrongPNTRegularizedCenterTransport
import SmollReemanian.StrongPNTRadiusThreeDisk
import SmollReemanian.StrongPNTSquareLogDerivativeBridge
import SmollReemanian.StrongPNTThetaPrimeCoordinate

/-!
# Small analytic strong-theorem endpoints

This module gives the compact runner a stable surface for externally verified
analytic micro-goals:

* the quantitative W9 exclusion radius for the actual squared zero scale;
* its inverse-scale consequence;
* conditional Cauchy derivative envelopes at `s = 3/2`;
* exact all-order Taylor transport from `s = 3/2` to `s = 1/2`;
* the W9-certified radius-three zero-free disk for the zeta-one factor;
* the exact square-coordinate logarithmic-derivative identity;
* the exact theta-coordinate prime decomposition at the shifted anchor.

The Cauchy endpoints retain their explicit boundary-sphere premises. None of
these endpoints supplies an effective finite remainder, Bernstein contraction,
or an RH witness.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian
namespace StrongTheorems
namespace Analytic

open AngularMaster RH_HilbertLimit

/-- The W9 height gap puts every actual squared pullback scale outside
`169 / 4`. -/
theorem zeroScaleOutsideW9Radius (i : ActualPairIndex) :
    (169 / 4 : ℝ) < ‖actualComplexScale i‖ :=
  actualComplexScale_norm_gt_169_div_4 i

/-- The same W9 gap gives the uniform inverse-scale radius `4 / 169`. -/
theorem inverseZeroScaleBound (i : ActualPairIndex) :
    ‖(actualComplexScale i)⁻¹‖ < (4 / 169 : ℝ) :=
  actualComplexScale_inv_norm_lt_4_div_169 i

/-- A supplied boundary-sphere norm bound gives an explicit all-order
Cauchy estimate at the prime anchor `s = 3/2`. -/
theorem cauchyDerivativeEnvelope
    (C : ℝ) (hC : RegularizedPrimeSphereBound C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
      n.factorial * C / (4 / 3 : ℝ) ^ n :=
  regularizedPrimeLogDerivative_deriv_bound_of_sphereBound C hC n

/-- Exact all-order Taylor transport from the prime anchor `s = 3/2` to the
critical-center point `s = 1/2`. -/
theorem exactCenterTaylorTransport (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n)
              regularizedPrimeLogDerivative (3 / 2 : ℂ)))
      (iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)) :=
  regularizedPrimeLogDerivative_centerTaylor_hasSum n

/-- W9 and the explicit trivial-zero location exclude every zeta-one zero
from the closed disk centered at `3/2` with radius `3`. -/
theorem zetaOneZeroFreeOnRadiusThree
    {s : ℂ} (hs : s ∈ Metric.closedBall (3 / 2 : ℂ) (3 : ℝ)) :
    riemannZeta₁ s ≠ 0 :=
  riemannZetaOne_ne_zero_closedBall_three hs

/-- A supplied boundary bound on the W9-certified radius-three contour gives
the stronger all-order Cauchy estimate at `s = 3/2`. -/
theorem radiusThreeCauchyDerivativeEnvelope
    (C : ℝ) (hC : RegularizedPrimeSphereBoundThree C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
      n.factorial * C / (3 : ℝ) ^ n :=
  regularizedPrimeLogDerivative_deriv_bound_radiusThree C hC n

/-- Exact global square-coordinate logarithmic-derivative bridge. -/
theorem squareCoordinateLogDerivative (w : ℂ) :
    logDeriv AWPIRH.centeredXi w =
      (2 : ℂ) * w * actualLogDerivative (w ^ 2) :=
  centeredXi_logDeriv_eq_two_mul_actualLogDerivative_square w

/-- The theta-coordinate prime decomposition at the shifted anchor. -/
theorem thetaPrimeCoordinateAtOne :
    actualLogDerivative 1 =
      (1 / 2 : ℂ) *
        (1 / (3 / 2 : ℂ) +
          logDeriv Complex.Gammaℝ (3 / 2 : ℂ) -
          regularizedPrimeLogDerivative (3 / 2 : ℂ)) :=
  actualLogDerivative_one_primeCoordinate

end Analytic
end StrongTheorems
end SmollReemanian
