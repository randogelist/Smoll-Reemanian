import SmollReemanian.StrongTheoremsAnalytic

/-!
Exact-type regression tests for the small analytic strong-theorem endpoints.
This module is compiled and retained by the external witness runner; it adds
no axiom, witness, or semantic premise.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian
namespace StrongTheorems

open AngularMaster RH_HilbertLimit

example (i : ActualPairIndex) :
    (169 / 4 : ℝ) < ‖actualComplexScale i‖ :=
  Analytic.zeroScaleOutsideW9Radius i

example (i : ActualPairIndex) :
    ‖(actualComplexScale i)⁻¹‖ < (4 / 169 : ℝ) :=
  Analytic.inverseZeroScaleBound i

example (C : ℝ) (hC : RegularizedPrimeSphereBound C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
      n.factorial * C / (4 / 3 : ℝ) ^ n :=
  Analytic.cauchyDerivativeEnvelope C hC n

example (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n)
              regularizedPrimeLogDerivative (3 / 2 : ℂ)))
      (iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)) :=
  Analytic.exactCenterTaylorTransport n

example {s : ℂ}
    (hs : s ∈ Metric.closedBall (3 / 2 : ℂ) (3 : ℝ)) :
    riemannZeta₁ s ≠ 0 :=
  Analytic.zetaOneZeroFreeOnRadiusThree hs

example (C : ℝ) (hC : RegularizedPrimeSphereBoundThree C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
      n.factorial * C / (3 : ℝ) ^ n :=
  Analytic.radiusThreeCauchyDerivativeEnvelope C hC n

end StrongTheorems
end SmollReemanian
