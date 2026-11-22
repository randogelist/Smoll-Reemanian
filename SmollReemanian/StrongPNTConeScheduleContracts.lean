import SmollReemanian.StrongPNTConeSchedule

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

example (D : StrongPNTConeSchedule) (N : ℕ) :
    0 ≤ D.residual N :=
  D.residual_nonneg N

example (D : StrongPNTConeSchedule) (N : ℕ) :
    |actualNormalizedMoment N - D.approximation N| ≤ D.error N :=
  D.encloses_actual_moment N

example (D : StrongPNTConeSchedule) (N : ℕ) :
    D.lower N ≤ actualNormalizedMoment N :=
  D.lower_le_actualMoment N

example (D : StrongPNTConeSchedule) (N : ℕ) :
    actualNormalizedMoment N ≤ D.upper N :=
  D.actualMoment_le_upper N

example (D : StrongPNTConeSchedule) : StrongPNTMomentEnclosure :=
  D.toMomentEnclosure

example (D : StrongPNTConeSchedule) (A : ℝ)
    (hcontract : D.TelescopingContraction A) :
    _root_.RiemannHypothesis :=
  D.nativeRH_of_telescoping A hcontract

example (D : StrongPNTConeSchedule) (hfits : D.AllWindowFits) :
    _root_.RiemannHypothesis :=
  D.nativeRH_of_allWindowFits hfits

end SmollReemanian
