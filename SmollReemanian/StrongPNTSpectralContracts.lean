import SmollReemanian.StrongPNTSpectralEnclosure

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    (∑ i ∈ D.included, canonicalNode i ^ (N + 1)) + D.tail N =
      (actualNormalizedMoment N : ℂ) :=
  D.included_add_tail_eq_actualMoment N

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    actualNormalizedMoment N - D.approximation N = (D.tail N).re :=
  D.actualMoment_sub_approximation_eq_tail_re N

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    ‖D.tail N‖ ≤ D.mass * D.radius ^ N :=
  D.tail_norm_le N

example (D : StrongPNTSpectralTailData) (N : ℕ) :
    |actualNormalizedMoment N - D.approximation N| ≤
      D.mass * D.radius ^ N :=
  D.encloses_actual_moment N

example (D : StrongPNTSpectralTailData) :
    StrongPNTMomentEnclosure :=
  D.toMomentEnclosure

example (D : StrongPNTSpectralTailData) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D.toMomentEnclosure 10 A) :
    _root_.RiemannHypothesis :=
  D.nativeRH_of_spectralTail_telescoping A hcontract

end SmollReemanian
