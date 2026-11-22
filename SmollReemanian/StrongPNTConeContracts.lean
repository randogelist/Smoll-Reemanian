import SmollReemanian.StrongPNTConePrefix

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

example (i : ActualPairIndex) : 0 ≤ (canonicalNode i).re :=
  canonicalNode_re_nonneg_of_w9 i

example (i : ActualPairIndex) :
    ‖canonicalNode i‖ ≤ (85 / 84 : ℝ) * (canonicalNode i).re :=
  canonicalNode_norm_le_coneRe i

example (s : Finset ActualPairIndex) :
    0 ≤ coneResidualReal s :=
  coneResidualReal_nonneg s

example (s : Finset ActualPairIndex) :
    (∑' i : SpectralOutside s, (canonicalNode i.1).re) =
      coneResidualReal s :=
  outside_re_tsum_eq_residual s

example (s : Finset ActualPairIndex) (i : SpectralOutside s) :
    ‖canonicalNode i.1‖ ≤ coneResidualBound s :=
  outside_norm_le_coneResidualBound s i

example (s : Finset ActualPairIndex) :
    (∑' i : SpectralOutside s, ‖canonicalNode i.1‖) ≤
      coneResidualBound s :=
  outside_norm_tsum_le_coneResidualBound s

example (s : Finset ActualPairIndex) :
    StrongPNTSpectralTailData :=
  coneSpectralTailData s

example (s : Finset ActualPairIndex) :
    StrongPNTMomentEnclosure :=
  coneMomentEnclosure s

example (s : Finset ActualPairIndex) (N : ℕ) :
    |actualNormalizedMoment N - (coneMomentEnclosure s).approximation N| ≤
      coneResidualBound s ^ (N + 1) :=
  coneMomentEnclosure_error s N

example (s : Finset ActualPairIndex) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction
      (coneMomentEnclosure s) 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_conePrefix_telescoping s A hcontract

end SmollReemanian
