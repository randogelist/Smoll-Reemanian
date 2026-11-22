import SmollReemanian.ActualMomentEnergyWindow
import Mathlib.Tactic.Ring

/-!
# Strong-PNT moment-enclosure harness

This file supplies only the exact arithmetic handoff from a certified enclosure
of each literal actual xi moment to the already verified Bernstein energy
window.  It does not construct the enclosure from the prime number theorem.
That smoothed explicit-formula and tail-estimate edge remains visible.

No local Lean or Lake execution was performed.  External CI is the only
compiler and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Positive quadratic coefficient of the exact one-free-moment window. -/
def actualMomentWindowCoeff (N : ℕ) : ℝ :=
  coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)

/-- Center shift in the exact one-free-moment quadratic window. -/
def actualMomentWindowCenter (N : ℕ) : ℝ :=
  crossEnergy (Finset.range (N + 1))
      (nextBernsteinBaseline actualNormalizedMoment N)
      (bernsteinLeadingCoeff N) /
    actualMomentWindowCoeff N

/-- Available cap-one slack after completing the square. -/
def actualMomentWindowSlack (N : ℕ) : ℝ :=
  1 -
    (baseEnergy (Finset.range (N + 1))
        (nextBernsteinBaseline actualNormalizedMoment N) -
      crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline actualNormalizedMoment N)
          (bernsteinLeadingCoeff N) ^ 2 /
        actualMomentWindowCoeff N)

/-- Intended output of a smoothed explicit-prime formula plus a strong-PNT tail
bound.  The analytic construction of these fields is deliberately not hidden. -/
structure StrongPNTMomentEnclosure where
  approximation : ℕ → ℝ
  error : ℕ → ℝ
  error_nonneg : ∀ N : ℕ, 0 ≤ error N
  encloses_actual_moment : ∀ N : ℕ,
    |actualNormalizedMoment N - approximation N| ≤ error N

/-- Finite arithmetic condition saying that the approximation, enlarged by its
certified tail radius, lies inside the exact Bernstein moment window. -/
def StrongPNTWindowFit (D : StrongPNTMomentEnclosure) (N : ℕ) : Prop :=
  actualMomentWindowCoeff N *
      (|D.approximation N + actualMomentWindowCenter N| + D.error N) ^ 2 ≤
    actualMomentWindowSlack N

/-- A certified moment enclosure fitting inside the enlarged quadratic window
implies the literal actual-moment energy window. -/
theorem actualMomentEnergyWindow_of_strongPNTWindowFit
    (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : StrongPNTWindowFit D N) :
    ActualMomentEnergyWindow N := by
  have hcoeff : 0 ≤ actualMomentWindowCoeff N := by
    exact (bernsteinLeadingCoeff_energy_pos N).le
  have herr : 0 ≤ D.error N := D.error_nonneg N
  have htriangle :
      |actualNormalizedMoment N + actualMomentWindowCenter N| ≤
        |D.approximation N + actualMomentWindowCenter N| + D.error N := by
    calc
      |actualNormalizedMoment N + actualMomentWindowCenter N| =
          |(actualNormalizedMoment N - D.approximation N) +
            (D.approximation N + actualMomentWindowCenter N)| := by
              congr 1
              ring
      _ ≤ |actualNormalizedMoment N - D.approximation N| +
            |D.approximation N + actualMomentWindowCenter N| :=
          abs_add _ _
      _ ≤ D.error N +
            |D.approximation N + actualMomentWindowCenter N| :=
          add_le_add_right (D.encloses_actual_moment N) _
      _ = |D.approximation N + actualMomentWindowCenter N| + D.error N := by
          ring
  have hsquare :
      |actualNormalizedMoment N + actualMomentWindowCenter N| ^ 2 ≤
        (|D.approximation N + actualMomentWindowCenter N| + D.error N) ^ 2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self
        (abs_nonneg (actualNormalizedMoment N + actualMomentWindowCenter N))
        htriangle
  have hscaled :
      actualMomentWindowCoeff N *
          |actualNormalizedMoment N + actualMomentWindowCenter N| ^ 2 ≤
        actualMomentWindowCoeff N *
          (|D.approximation N + actualMomentWindowCenter N| + D.error N) ^ 2 :=
    mul_le_mul_of_nonneg_left hsquare hcoeff
  have hwindow :
      actualMomentWindowCoeff N *
          (actualNormalizedMoment N + actualMomentWindowCenter N) ^ 2 ≤
        actualMomentWindowSlack N := by
    calc
      actualMomentWindowCoeff N *
          (actualNormalizedMoment N + actualMomentWindowCenter N) ^ 2 =
        actualMomentWindowCoeff N *
          |actualNormalizedMoment N + actualMomentWindowCenter N| ^ 2 := by
            rw [sq_abs]
      _ ≤ actualMomentWindowCoeff N *
          (|D.approximation N + actualMomentWindowCenter N| + D.error N) ^ 2 :=
        hscaled
      _ ≤ actualMomentWindowSlack N := hfit
  simpa only [ActualMomentEnergyWindow, actualMomentWindowCoeff,
    actualMomentWindowCenter, actualMomentWindowSlack] using hwindow

/-- Strong-PNT contraction target: the current W9-seeded window supplies enough
input to certify the enlarged next-moment fit. -/
def StrongPNTBernsteinContraction (D : StrongPNTMomentEnclosure) : Prop :=
  ∀ N : ℕ, 9 ≤ N →
    ActualMomentEnergyWindow N → StrongPNTWindowFit D (N + 1)

/-- The contraction target supplies the exact semantic successor required by
the W9-seeded harness. -/
theorem actualMomentEnergyStepFromNine_of_strongPNTBernsteinContraction
    (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    ActualMomentEnergyStepFromNine := by
  intro N hN hcurrent
  exact actualMomentEnergyWindow_of_strongPNTWindowFit D (N + 1)
    (hcontract N hN hcurrent)

/-- A proved strong-PNT Bernstein contraction closes literal native RH through
the already verified W9-seeded equivalence. -/
theorem nativeRH_of_strongPNTBernsteinContraction
    (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    _root_.RiemannHypothesis := by
  apply ACTUAL_MOMENT_ENERGY_STEP_FROM_NINE_IFF_NATIVE_RH.mp
  exact actualMomentEnergyStepFromNine_of_strongPNTBernsteinContraction
    D hcontract

/-- Non-recursive alternative: every post-W9 approximation fits its exact
window. -/
def StrongPNTAllWindowFits (D : StrongPNTMomentEnclosure) : Prop :=
  ∀ N : ℕ, 10 ≤ N → StrongPNTWindowFit D N

/-- All certified post-W9 fits also close native RH. -/
theorem nativeRH_of_strongPNTAllWindowFits
    (D : StrongPNTMomentEnclosure)
    (hfits : StrongPNTAllWindowFits D) :
    _root_.RiemannHypothesis := by
  apply ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH.mp
  intro N hN
  exact actualMomentEnergyWindow_of_strongPNTWindowFit D N (hfits N hN)

/-- First nontrivial experiment: a certified degree-ten fit extends W9 to the
literal degree-ten actual-moment window. -/
theorem actualMomentEnergyWindow_ten_of_strongPNTWindowFit
    (D : StrongPNTMomentEnclosure)
    (hfit : StrongPNTWindowFit D 10) :
    ActualMomentEnergyWindow 10 :=
  actualMomentEnergyWindow_of_strongPNTWindowFit D 10 hfit

end SmollReemanian
