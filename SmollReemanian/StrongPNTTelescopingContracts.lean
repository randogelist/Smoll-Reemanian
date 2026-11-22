import SmollReemanian.StrongPNTTelescoping

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- Exact signed-margin interpretation of the enlarged Strong-PNT window. -/
example (D : StrongPNTMomentEnclosure) (N : ℕ) :
    StrongPNTWindowFit D N ↔ 0 ≤ strongPNTFitMargin D N :=
  strongPNTWindowFit_iff_margin_nonneg D N

/-- Exact quantitative lower bound propagated by the telescoping recurrence. -/
example (D : StrongPNTMomentEnclosure) (start : ℕ) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D start A) :
    ∀ N : ℕ, start ≤ N →
      strongPNTReserve A N ≤ strongPNTFitMargin D N :=
  strongPNTFitMargin_lower_bound_of_telescoping D start A hcontract

/-- Exact post-W9 fit family generated from a degree-ten recurrence. -/
example (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    StrongPNTAllWindowFits D :=
  strongPNTAllWindowFits_of_telescopingFromTen D A hcontract

/-- Exact native-RH endpoint for the quantitative recurrence. -/
example (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTTelescopingFromTen D A hcontract

/-- The raw packet checker only validates its finite rational representation. -/
example (C : StrongPNTTailPacket) :
    C.check = true ↔ 0 < C.reserveDenominator :=
  StrongPNTTailPacket.check_eq_true_iff C

/-- The analytic soundness obligation remains a visible premise. -/
example (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    StrongPNTTelescopingContraction D 10 C.reserve :=
  C.telescopingContraction_of_check D hcheck hsound

/-- Exact checked-tail caller with no hidden candidate admission. -/
example (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    _root_.RiemannHypothesis :=
  C.nativeRH_of_checkedTailPacket D hcheck hsound

example : StrongPNTTailPacket.unitReserve.check = true :=
  StrongPNTTailPacket.unitReserve_check

example : StrongPNTTailPacket.rejectedZeroDenominator.check = false :=
  StrongPNTTailPacket.rejectedZeroDenominator_check

end SmollReemanian
