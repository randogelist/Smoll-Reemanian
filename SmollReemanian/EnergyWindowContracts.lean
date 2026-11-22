import SmollReemanian.StrongPNTShiftedAnchor

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Exact contract for the lower finite Cauchy bound. -/
example (u : ℕ → ℝ) (N : ℕ) :
    bernsteinEnergy u N ≤ (rowVariation u N) ^ 2 :=
  BERNSTEIN_ENERGY_LE_VARIATION_SQ u N

/-- Exact contract for the upper finite Cauchy bound. -/
example (u : ℕ → ℝ) (N : ℕ) :
    (rowVariation u N) ^ 2 ≤ (N + 1 : ℝ) * bernsteinEnergy u N :=
  BERNSTEIN_VARIATION_SQ_LE_CARD_ENERGY u N

/-- The uniform energy premise remains fully visible in the native RH caller. -/
example (M : ℝ) (hM : 0 < M)
    (hE : ∀ N : ℕ, bernsteinEnergy actualNormalizedMoment N ≤ M) :
    _root_.RiemannHypothesis :=
  BERNSTEIN_UNIFORM_ENERGY_IMPLIES_RH M hM hE

/-- Exact all-degree uniform-energy equivalence. -/
example :
    (∃ M : ℝ, 0 < M ∧
      ∀ N : ℕ, bernsteinEnergy actualNormalizedMoment N ≤ M) ↔
      _root_.RiemannHypothesis :=
  BERNSTEIN_UNIFORM_ENERGY_IFF_NATIVE_RH

/-- Exact affine dependence of one Bernstein row on its newest moment. -/
example (u : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) (t : ℝ) :
    bernsteinWeight (fun k => if k = N then t else u k) N j =
      nextBernsteinBaseline u N j + bernsteinLeadingCoeff N j * t :=
  bernsteinWeight_overwriteNth u N j hj t

/-- The two integrated energy definitions are definitionally identical. -/
example (u : ℕ → ℝ) (N : ℕ) :
    bernsteinQuadraticEnergy u N = bernsteinEnergy u N :=
  bernsteinQuadraticEnergy_eq_bernsteinEnergy u N

/-- Exact one-free-moment quadratic window. -/
example (u : ℕ → ℝ) (N : ℕ) (cap : ℝ) :
    bernsteinQuadraticEnergy u N ≤ cap ↔
      coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) *
        (u N + crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) /
          coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) ^ 2 ≤
      cap - (baseEnergy (Finset.range (N + 1)) (nextBernsteinBaseline u N) -
        crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) ^ 2 /
        coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) :=
  BERNSTEIN_NTH_MOMENT_WINDOW_IFF u N cap

/-- Exact degree-ten leading coefficient. -/
example :
    coeffEnergy (Finset.range 11) (bernsteinLeadingCoeff 10) = (184756 : ℝ) :=
  bernsteinLeadingCoeff_energy_ten

/-- Exact actual degree-ten cap characterization, with no cap supplied. -/
example (cap : ℝ) :
    bernsteinQuadraticEnergy actualNormalizedMoment 10 ≤ cap ↔
      (184756 : ℝ) *
        (actualNormalizedMoment 10 + actualDegreeTenCross / 184756) ^ 2 ≤
      cap - (actualDegreeTenBase - actualDegreeTenCross ^ 2 / 184756) :=
  BERNSTEIN_ENERGY_WINDOW_ACTUAL_TEN cap

/-- Exact identification of the displayed actual-moment window. -/
example (N : ℕ) :
    ActualMomentEnergyWindow N ↔
      bernsteinEnergy actualNormalizedMoment N ≤ 1 :=
  actualMomentEnergyWindow_iff_energy_le_one N

/-- W9 supplies the unit-energy seed through degree nine. -/
example (N : ℕ) (hN : N ≤ 9) :
    bernsteinEnergy actualNormalizedMoment N ≤ 1 :=
  actualBernsteinEnergy_le_one_through_nine N hN

/-- Exact all-degree post-W9 window equivalence. -/
example :
    (∀ N : ℕ, 10 ≤ N → ActualMomentEnergyWindow N) ↔
      _root_.RiemannHypothesis :=
  ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH

/-- Exact W9-seeded scalar successor equivalence. -/
example :
    ActualMomentEnergyStepFromNine ↔ _root_.RiemannHypothesis :=
  ACTUAL_MOMENT_ENERGY_STEP_FROM_NINE_IFF_NATIVE_RH

/-- The analytic enclosure remains a visible premise. -/
example (D : StrongPNTMomentEnclosure) (N : ℕ) :
    |actualNormalizedMoment N - D.approximation N| ≤ D.error N :=
  D.encloses_actual_moment N

/-- Exact arithmetic enclosure-to-window handoff. -/
example (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : StrongPNTWindowFit D N) :
    ActualMomentEnergyWindow N :=
  actualMomentEnergyWindow_of_strongPNTWindowFit D N hfit

/-- Exact contraction-to-successor handoff. -/
example (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    ActualMomentEnergyStepFromNine :=
  actualMomentEnergyStepFromNine_of_strongPNTBernsteinContraction D hcontract

/-- Exact conditional native-RH endpoint for a proved contraction. -/
example (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTBernsteinContraction D hcontract

/-- Exact conditional native-RH endpoint for all post-W9 certified fits. -/
example (D : StrongPNTMomentEnclosure)
    (hfits : StrongPNTAllWindowFits D) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTAllWindowFits D hfits

/-- Exact shifted theta-to-xi logarithmic-derivative anchor. -/
example :
    actualLogDerivative 1 =
      deriv AWPIRH.xi (3 / 2 : ℂ) /
        (2 * AWPIRH.xi (3 / 2 : ℂ)) :=
  actualLogDerivative_one_eq_xiLogDerivative

/-- Exact von-Mangoldt Dirichlet series at the shifted anchor. -/
example :
    -deriv riemannZeta (3 / 2 : ℂ) / riemannZeta (3 / 2 : ℂ) =
      ∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / (n : ℂ) ^ (3 / 2 : ℂ) :=
  vonMangoldt_logDerivative_threeHalves

end SmollReemanian
