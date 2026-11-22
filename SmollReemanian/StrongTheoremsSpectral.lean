import SmollReemanian.StrongPNTSpectralEnclosure
import SmollReemanian.StrongPNTConePrefix
import SmollReemanian.StrongPNTDualEnvelopes

/-!
# Stable spectral-prefix and dual-envelope theorem batch

This facade groups the exact finite-plus-tail identities, W9 cone enclosure,
and monotone dual-envelope construction.  It does not construct an effective
zero enumeration or a uniform post-W9 fit.

Only source-matched external CI may compile and audit these declarations.
Local Lean and Lake execution remain forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian
namespace StrongTheorems
namespace Spectral

open RH_HilbertLimit

/-- A finite canonical power sum plus the omitted spectral tail is the literal
actual normalized moment. -/
theorem exactFinitePlusTail
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    (∑ i ∈ D.included, canonicalNode i ^ (N + 1)) + D.tail N =
      (actualNormalizedMoment N : ℂ) :=
  D.included_add_tail_eq_actualMoment N

/-- Exact real error identity for the finite spectral approximation. -/
theorem exactTailRealError
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    actualNormalizedMoment N - D.approximation N =
      (D.tail N).re :=
  D.actualMoment_sub_approximation_eq_tail_re N

/-- Uniform geometric norm bound for the omitted complex tail. -/
theorem geometricTailNormBound
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    ‖D.tail N‖ ≤ D.mass * D.radius ^ N :=
  D.tail_norm_le N

/-- Spectral prefix data canonically builds the semantic moment-enclosure
interface. -/
def spectralMomentEnclosure
    (D : StrongPNTSpectralTailData) :
    StrongPNTMomentEnclosure :=
  D.toMomentEnclosure

/-- A spectral enclosure with the quantitative telescoping contraction closes
literal native RH. -/
theorem spectralTailTelescopingGivesRH
    (D : StrongPNTSpectralTailData) (A : ℝ)
    (hcontract :
      StrongPNTTelescopingContraction D.toMomentEnclosure 10 A) :
    _root_.RiemannHypothesis :=
  D.nativeRH_of_spectralTail_telescoping A hcontract

/-- The W9 cone gives an exact geometric error for every finite canonical
spectral prefix. -/
theorem conePrefixMomentError
    (s : Finset ActualPairIndex) (N : ℕ) :
    |actualNormalizedMoment N -
      (coneMomentEnclosure s).approximation N| ≤
        coneResidualBound s ^ (N + 1) :=
  coneMomentEnclosure_error s N

/-- A finite W9-cone prefix whose induced enclosure satisfies the telescoping
contraction closes literal native RH. -/
theorem conePrefixTelescopingGivesRH
    (s : Finset ActualPairIndex) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction
      (coneMomentEnclosure s) 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_conePrefix_telescoping s A hcontract

/-- Every finite dual lower envelope remains below the actual moment. -/
theorem dualLowerBoundsActual
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ actualNormalizedMoment N :=
  dualMomentLower_le_actual snapshots N

/-- Every finite dual upper envelope remains above the actual moment. -/
theorem actualBoundsDualUpper
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    actualNormalizedMoment N ≤ dualMomentUpper snapshots N :=
  actual_le_dualMomentUpper snapshots N

/-- Adding a spectral snapshot can only raise the dual lower channel. -/
theorem dualLowerMonotone
    (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentLower snapshots N ≤
      dualMomentLower (s :: snapshots) N :=
  dualMomentLower_le_cons snapshots s N

/-- Adding a spectral snapshot can only lower the dual upper channel. -/
theorem dualUpperMonotone
    (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentUpper (s :: snapshots) N ≤
      dualMomentUpper snapshots N :=
  dualMomentUpper_cons_le snapshots s N

/-- The two finite spectral channels never cross. -/
theorem dualEnvelopesDoNotCross
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ dualMomentUpper snapshots N :=
  dualMomentLower_le_dualMomentUpper snapshots N

/-- A finite snapshot list canonically builds a two-sided semantic moment
enclosure. -/
def dualEnvelope
    (snapshots : List (Finset ActualPairIndex)) :
    StrongPNTMomentEnclosure :=
  dualMomentEnclosure snapshots

/-- Uniform fits of the constructed dual envelope close literal native RH. -/
theorem dualEnvelopeFitsGiveRH
    (snapshots : List (Finset ActualPairIndex))
    (hfits :
      StrongPNTAllWindowFits (dualMomentEnclosure snapshots)) :
    _root_.RiemannHypothesis :=
  nativeRH_of_dualMomentEnclosure_fits snapshots hfits

end Spectral
end StrongTheorems
end SmollReemanian
