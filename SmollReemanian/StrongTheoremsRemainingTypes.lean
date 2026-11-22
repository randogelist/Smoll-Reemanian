import SmollReemanian.StrongTheorems

/-!
Exact-type regression checks for the remaining verified spectral and
coordinate endpoints.  This file introduces no theorem, axiom, candidate,
or witness and is compiled only by the authorized external CI runner.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian
namespace StrongTheorems

open RH_HilbertLimit

example (snapshots : List (Finset ActualPairIndex)) (N : ℕ)
    (hfit : DualEndpointWindowFit snapshots N) :
    ActualMomentEnergyWindow N :=
  Spectral.dualEndpointFitGivesEnergyWindow snapshots N hfit

example (snapshots : List (Finset ActualPairIndex))
    (hfits : ∀ N : ℕ, 10 ≤ N → DualEndpointWindowFit snapshots N) :
    _root_.RiemannHypothesis :=
  Spectral.allDualEndpointFitsGiveRH snapshots hfits

example (h : CofinalOnLineCanonicalMass) :
    _root_.RiemannHypothesis :=
  Spectral.cofinalOnLineMassGivesRH h

example (w : ℂ) :
    logDeriv AWPIRH.centeredXi w =
      (2 : ℂ) * w * actualLogDerivative (w ^ 2) :=
  Analytic.squareCoordinateLogDerivative w

example :
    actualLogDerivative 1 =
      (1 / 2 : ℂ) *
        (1 / (3 / 2 : ℂ) +
          logDeriv Complex.Gammaℝ (3 / 2 : ℂ) -
          regularizedPrimeLogDerivative (3 / 2 : ℂ)) :=
  Analytic.thetaPrimeCoordinateAtOne

end StrongTheorems
end SmollReemanian
