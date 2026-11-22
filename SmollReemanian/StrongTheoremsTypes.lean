import SmollReemanian.StrongTheorems

/-!
Exact-type regression tests for the stable batched strong-theorem cutout
surface.  This module is compiled as an ordinary project source by the
external witness runner; it introduces no theorem, axiom, candidate, or
witness.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian
namespace StrongTheorems

open RH_HilbertLimit

-- Core ten-entry interface.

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

-- Finite W9 and calibration batch.

example (u : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1),
      fallingNat j k * bernsteinWeight u N j) =
      fallingNat N k * u k :=
  Finite.factorialCalibration u N k hk

example (u : ℕ → ℝ) :
    gridMoment u 9 2 =
      (8 / 9 : ℝ) * u 2 + (1 / 9 : ℝ) * u 1 :=
  Finite.gridNineSecondMoment u

example (u : ℕ → ℝ) (ε : ℝ) (N j : ℕ)
    (hN : N ≤ 9) (hj : j ≤ N) :
    bernsteinWeight (perturbTenth u ε) N j =
      bernsteinWeight u N j :=
  Finite.degreeTenPerturbationPreservesPrefix u ε N j hN hj

example (j : ℕ) (hj : j ≤ 9) :
    ((10 : ℝ) - j) * degreeTenKernel j +
      ((j : ℝ) + 1) * degreeTenKernel (j + 1) = 0 :=
  Finite.degreeTenKernelCoarsening j hj

example (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N) :
    0 ≤ bernsteinWeight hypergeomNine N j :=
  Finite.hypergeomNineRowsNonnegative N j hN hj

example (N : ℕ) (hN : N ≤ 9) :
    rowVariation hypergeomNine N = 1 :=
  Finite.hypergeomNineVariationOne N hN

example :
    ¬ Nonempty (PositiveRealization hypergeomNine) :=
  Finite.hypergeomNineNoPositiveRealization

example :
    ¬ (∀ u : ℕ → ℝ, u 0 = 1 →
      (∀ N j : ℕ, N ≤ 9 → j ≤ N →
        0 ≤ bernsteinWeight u N j) →
      Nonempty (PositiveRealization u)) :=
  Finite.finitePrefixDoesNotImplyPositiveRealization

example :
    W9Certificate.check W9Certificate.w9 = true :=
  Finite.w9FiniteSeedAccepted

example :
    ¬ ∃ W : W9Certificate.Forward.ForwardWitness, W.check = true :=
  Finite.noAcceptedLegacyForwardWitness

-- Bernstein-energy and Strong-PNT batch.

example (M : ℝ) (hM : 0 < M)
    (hE : ∀ n : ℕ,
      bernsteinEnergy actualNormalizedMoment n ≤ M) :
    _root_.RiemannHypothesis :=
  Energy.uniformEnergyImpliesRH M hM hE

example :
    (∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, bernsteinEnergy actualNormalizedMoment n ≤ M) ↔
      _root_.RiemannHypothesis :=
  Energy.uniformEnergyIffRH

example (N : ℕ) (hN : N ≤ 9) :
    ActualMomentEnergyWindow N :=
  Energy.w9EnergyWindowsThroughNine N hN

example :
    (∀ N : ℕ, 10 ≤ N → ActualMomentEnergyWindow N) ↔
      _root_.RiemannHypothesis :=
  Energy.postW9EnergyWindowsIffRH

example :
    ActualMomentEnergyStepFromNine ↔ _root_.RiemannHypothesis :=
  Energy.energyStepFromNineIffRH

example (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : StrongPNTWindowFit D N) :
    ActualMomentEnergyWindow N :=
  Energy.strongPNTFitGivesEnergyWindow D N hfit

example (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    ActualMomentEnergyStepFromNine :=
  Energy.strongPNTContractionGivesEnergyStep D hcontract

example (D : StrongPNTMomentEnclosure)
    (hfits : StrongPNTAllWindowFits D) :
    _root_.RiemannHypothesis :=
  Energy.allStrongPNTFitsGiveRH D hfits

example (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    _root_.RiemannHypothesis :=
  Energy.checkedTailPacketGivesRH C D hcheck hsound

-- Spectral-prefix and dual-envelope batch.

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    (∑ i ∈ D.included, canonicalNode i ^ (N + 1)) + D.tail N =
      (actualNormalizedMoment N : ℂ) :=
  Spectral.exactFinitePlusTail D N

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    actualNormalizedMoment N - D.approximation N =
      (D.tail N).re :=
  Spectral.exactTailRealError D N

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    ‖D.tail N‖ ≤ D.mass * D.radius ^ N :=
  Spectral.geometricTailNormBound D N

example (D : StrongPNTSpectralTailData) :
    StrongPNTMomentEnclosure :=
  Spectral.spectralMomentEnclosure D

example (D : StrongPNTSpectralTailData) (A : ℝ)
    (hcontract :
      StrongPNTTelescopingContraction D.toMomentEnclosure 10 A) :
    _root_.RiemannHypothesis :=
  Spectral.spectralTailTelescopingGivesRH D A hcontract

example (s : Finset ActualPairIndex) (N : ℕ) :
    |actualNormalizedMoment N -
      (coneMomentEnclosure s).approximation N| ≤
        coneResidualBound s ^ (N + 1) :=
  Spectral.conePrefixMomentError s N

example (s : Finset ActualPairIndex) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction
      (coneMomentEnclosure s) 10 A) :
    _root_.RiemannHypothesis :=
  Spectral.conePrefixTelescopingGivesRH s A hcontract

example (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ actualNormalizedMoment N :=
  Spectral.dualLowerBoundsActual snapshots N

example (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    actualNormalizedMoment N ≤ dualMomentUpper snapshots N :=
  Spectral.actualBoundsDualUpper snapshots N

example (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentLower snapshots N ≤
      dualMomentLower (s :: snapshots) N :=
  Spectral.dualLowerMonotone snapshots s N

example (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentUpper (s :: snapshots) N ≤
      dualMomentUpper snapshots N :=
  Spectral.dualUpperMonotone snapshots s N

example (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ dualMomentUpper snapshots N :=
  Spectral.dualEnvelopesDoNotCross snapshots N

example (snapshots : List (Finset ActualPairIndex)) :
    StrongPNTMomentEnclosure :=
  Spectral.dualEnvelope snapshots

example (snapshots : List (Finset ActualPairIndex))
    (hfits :
      StrongPNTAllWindowFits (dualMomentEnclosure snapshots)) :
    _root_.RiemannHypothesis :=
  Spectral.dualEnvelopeFitsGiveRH snapshots hfits

-- Rational packet and cofinal-transport batch.

example (C : RationalRowPacket) (hcheck : C.check = true) :
    C.rowUpper + C.tail ≤ C.target :=
  Packets.rowPacketCheckArithmetic C hcheck

example (C : RationalRowPacket) (s : Finset ActualPairIndex)
    (hbox : C.NominalSound s) :
    rowVariation (coneMomentEnclosure s).approximation C.degree ≤
      (C.rowUpper : ℝ) :=
  Packets.rowPacketNominalVariation C s hbox

example (C : RationalRowPacket)
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (hnominal : C.NominalSound s)
    (htail :
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ C.degree ≤
          (C.tail : ℝ))
    (hcheck : C.check = true) :
    actualVariation C.degree ≤ (C.target : ℝ) :=
  Packets.rowPacketVariation
    C s lower hlower hnominal htail hcheck

example (h : CofinalSoundRationalRowPackets) :
    _root_.RiemannHypothesis :=
  Packets.cofinalRowPacketsGiveRH h

example (C : RationalMassPacket) (hcheck : C.check = true) :
    0 ≤ C.massRadius ∧
      C.massRadius *
        (1 + 2 * C.massRadius) ^ C.base.degree ≤
          C.base.tail :=
  Packets.massPacketCheckNumeric C hcheck

example (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hcheck : C.check = true) :
    coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
        (C.base.tail : ℝ) :=
  Packets.massPacketTrueTail C s hMass hcheck

example (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.check = true) :
    actualVariation C.base.degree ≤ (C.base.target : ℝ) :=
  Packets.massPacketVariation C s hMass hNominal hcheck

example (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ n ≤ k ∧ (1 : ℝ) / k ≤ ε :=
  Packets.discretePrecisionIndex n ε hε

example (h : DiscreteSoundRationalMassPackets) :
    CofinalNearOne actualVariation :=
  Packets.discretePacketsGiveCofinalVariation h

example (h : DiscreteSoundRationalMassPackets) :
    _root_.RiemannHypothesis :=
  Packets.discretePacketsGiveRH h

end StrongTheorems
end SmollReemanian
