import SmollReemanian.StrongTheorems

/-!
Exact-type regression tests for the stable strong-theorem cutout surface.
This module is compiled as an ordinary project source by the external witness
runner; it introduces no theorem, axiom, candidate, or witness.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian
namespace StrongTheorems

open RH_HilbertLimit

example (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    _root_.RiemannHypothesis :=
  nativeRH_of_semanticStrongPNT D hcontract

example (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_telescopingStrongPNT D A hcontract

example (s : Finset ActualPairIndex) (N j : ℕ) :
    bernsteinWeight (coneMomentEnclosure s).approximation N j =
      ∑ i ∈ s, (spectralTerm N j (canonicalNode i)).re :=
  directSpectralRow s N j

example (n : ℕ) :
    iteratedDeriv n actualLogDerivative (1 : ℂ) =
      iteratedDeriv n
        (fun z : ℂ =>
          sqrtJacobian z * xiPrimeArchimedeanBridge (shiftedXiCoordinate z))
        (1 : ℂ) :=
  primeArchimedeanDerivative n

example (n M : ℕ) (C : ℝ)
    (hC : ∀ z ∈ Metric.sphere (1 : ℂ) 2,
      ‖iteratedDeriv n actualLogDerivative z‖ ≤ C) :
    ‖iteratedDeriv n actualLogDerivative 0 -
        actualShiftedTaylorPartial n M‖ ≤
      2 * C / (2 : ℝ) ^ M :=
  shiftedTaylorRemainder n M C hC

example (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.check = true) :
    actualVariation C.base.degree ≤ (C.base.target : ℝ) :=
  rationalMassPacketVariation C s hMass hNominal hcheck

example (h : DiscreteSoundRationalMassPackets) :
    CofinalNearOne actualVariation :=
  cofinalActualVariation_of_discretePackets h

example (h : NativeThreeStageCertificate) :
    _root_.RiemannHypothesis :=
  nativeRH_of_threeStageCertificate h

example (R : ActualPositiveRealization) :
    _root_.RiemannHypothesis :=
  nativeRH_of_actualPositiveRealization R

example (K : ℕ) (H : ℕ → ℕ → ℝ)
    (anchor : ∀ j, H 8 j = 0)
    (step : W9Certificate.Forward.FluxStepFromEight K H) :
    _root_.RiemannHypothesis :=
  nativeRH_of_actualFluxInterface K H anchor step

end StrongTheorems
end SmollReemanian
