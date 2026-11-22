import SmollReemanian.StrongPNTWindowHarness
import SmollReemanian.StrongPNTTelescoping
import SmollReemanian.StrongPNTDirectSpectralRow
import SmollReemanian.StrongPNTShiftedTaylorRemainder
import SmollReemanian.StrongPNTAllOrderPrimeBridge
import SmollReemanian.StrongPNTRationalDiscreteSchedule
import SmollReemanian.PositiveRealization
import SmollReemanian.WitnessCaller
import SmollReemanian.StrongTheoremsFinite
import SmollReemanian.StrongTheoremsEnergy
import SmollReemanian.StrongTheoremsSpectral
import SmollReemanian.StrongTheoremsPackets
import SmollReemanian.StrongTheoremsAnalytic

/-!
# Stable strong-theorem entrypoints for the native three-stage cutout

This module collects the main already-derived StrongPNT/RH interfaces behind
one small import.  It deliberately preserves every analytic, packet-soundness,
cofinality, realization, and flux premise.  No package integrity check is
promoted into a mathematical premise and no RH witness is constructed here.

Compilation and transitive axiom evidence are authorized only in the matching
external CI environment.  Local Lean and Lake execution remain forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian
namespace StrongTheorems

open RH_HilbertLimit

/-- The semantic StrongPNT contraction reaches the literal Mathlib RH target. -/
theorem nativeRH_of_semanticStrongPNT
    (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTBernsteinContraction D hcontract

/-- The quantitative telescoping contraction from degree ten reaches RH. -/
theorem nativeRH_of_telescopingStrongPNT
    (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTTelescopingFromTen D A hcontract

/-- The finite actual canonical prefix has an exact directly evaluated
spectral Bernstein row, avoiding alternating reconstruction from rounded
moments. -/
theorem directSpectralRow
    (s : Finset ActualPairIndex) (N j : ℕ) :
    bernsteinWeight (coneMomentEnclosure s).approximation N j =
      ∑ i ∈ s, (spectralTerm N j (canonicalNode i)).re :=
  coneFiniteSpectralRow_eq_directTerms s N j

/-- Every shifted-anchor derivative equals the explicit prime/archimedean
model derivative at the same order. -/
theorem primeArchimedeanDerivative (n : ℕ) :
    iteratedDeriv n actualLogDerivative (1 : ℂ) =
      iteratedDeriv n
        (fun z : ℂ =>
          sqrtJacobian z * xiPrimeArchimedeanBridge (shiftedXiCoordinate z))
        (1 : ℂ) :=
  actualLogDerivative_iteratedDeriv_one_eq_primeArchimedean n

/-- A radius-two boundary certificate gives the explicit terminating Taylor
remainder used by the finite producer. -/
theorem shiftedTaylorRemainder
    (n M : ℕ) (C : ℝ)
    (hC : ∀ z ∈ Metric.sphere (1 : ℂ) 2,
      ‖iteratedDeriv n actualLogDerivative z‖ ≤ C) :
    ‖iteratedDeriv n actualLogDerivative 0 -
        actualShiftedTaylorPartial n M‖ ≤
      2 * C / (2 : ℝ) ^ M :=
  actualShiftedTaylor_remainder_norm_le n M C hC

/-- A finite accepted rational mass packet controls one literal actual
Bernstein variation row once its two external soundness premises are supplied. -/
theorem rationalMassPacketVariation
    (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.check = true) :
    actualVariation C.base.degree ≤ (C.base.target : ℝ) :=
  C.actualVariation_le_target_of_check s hMass hNominal hcheck

/-- Sound packets at every positive integer precision give the cofinal
near-one actual-variation statement. -/
theorem cofinalActualVariation_of_discretePackets
    (h : DiscreteSoundRationalMassPackets) :
    CofinalNearOne actualVariation :=
  cofinal_actualVariation_of_discreteSoundRationalMassPackets h

/-- Semantic target of the three native package stages.  The transport does
not construct this proposition; a producer must still discharge it. -/
abbrev NativeThreeStageCertificate : Prop :=
  DiscreteSoundRationalMassPackets

/-- A semantically sound three-stage certificate reaches literal native RH. -/
theorem nativeRH_of_threeStageCertificate
    (h : NativeThreeStageCertificate) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteSoundRationalMassPackets h

/-- The independent all-order positive-realization route remains available. -/
theorem nativeRH_of_actualPositiveRealization
    (R : ActualPositiveRealization) :
    _root_.RiemannHypothesis :=
  nativeRH_of_positiveRealization R

/-- The independent actual-flux route remains available without the legacy
finite checker grammar. -/
theorem nativeRH_of_actualFluxInterface
    (K : ℕ) (H : ℕ → ℕ → ℝ)
    (anchor : ∀ j, H 8 j = 0)
    (step : W9Certificate.Forward.FluxStepFromEight K H) :
    _root_.RiemannHypothesis :=
  nativeRH_of_actualFlux K H anchor step

end StrongTheorems
end SmollReemanian