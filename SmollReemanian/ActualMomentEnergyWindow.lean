import SmollReemanian.BernsteinMomentBridge
import SmollReemanian.BernsteinUniformEnergyCriterion
import W9Certificate.Actual
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-!
# W9-seeded actual xi moment-energy windows

For every degree, the exact Bernstein row energy is a strictly convex
quadratic in the single newest normalized moment.  The cap-one window below is
therefore a literal interval condition on the unchanged actual xi moment, with
all lower moments fixed by the kernel.

W9 proves the cap through degree nine.  Hence either all later windows, or a
uniform successor preserving the windows from degree nine, is equivalent to
literal Mathlib RH.  Neither all-order premise is proved here, and no finite
checker acceptance is asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- The explicit cap-one quadratic window for the actual normalized moment at
one degree. -/
def ActualMomentEnergyWindow (N : ℕ) : Prop :=
  coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) *
      (actualNormalizedMoment N +
        crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline actualNormalizedMoment N)
          (bernsteinLeadingCoeff N) /
        coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) ^ 2 ≤
    1 -
      (baseEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline actualNormalizedMoment N) -
        crossEnergy (Finset.range (N + 1))
            (nextBernsteinBaseline actualNormalizedMoment N)
            (bernsteinLeadingCoeff N) ^ 2 /
          coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N))

/-- The explicit window is exactly the unit bound on the actual row energy. -/
theorem actualMomentEnergyWindow_iff_energy_le_one (N : ℕ) :
    ActualMomentEnergyWindow N ↔
      bernsteinEnergy actualNormalizedMoment N ≤ 1 := by
  have h := (BERNSTEIN_NTH_MOMENT_WINDOW_IFF
    actualNormalizedMoment N (1 : ℝ)).symm
  simpa only [ActualMomentEnergyWindow,
    bernsteinQuadraticEnergy_eq_bernsteinEnergy] using h

/-- W9 gives the unit energy cap through degree nine. -/
theorem actualBernsteinEnergy_le_one_through_nine
    (N : ℕ) (hN : N ≤ 9) :
    bernsteinEnergy actualNormalizedMoment N ≤ 1 := by
  calc
    bernsteinEnergy actualNormalizedMoment N ≤
        (rowVariation actualNormalizedMoment N) ^ 2 :=
      BERNSTEIN_ENERGY_LE_VARIATION_SQ actualNormalizedMoment N
    _ = 1 := by
      have hV := W9Certificate.actualVariation_eq_one N hN
      change rowVariation actualNormalizedMoment N = 1 at hV
      rw [hV]
      norm_num

/-- The corresponding explicit windows hold through the W9 cutoff. -/
theorem actualMomentEnergyWindow_through_nine
    (N : ℕ) (hN : N ≤ 9) : ActualMomentEnergyWindow N := by
  exact (actualMomentEnergyWindow_iff_energy_le_one N).2
    (actualBernsteinEnergy_le_one_through_nine N hN)

/-- W9 initializes the degree-nine scalar successor route. -/
theorem actualMomentEnergyWindow_nine : ActualMomentEnergyWindow 9 := by
  exact actualMomentEnergyWindow_through_nine 9 (by omega)

/-- The sole semantic successor obligation after the degree-nine W9 seed. -/
def ActualMomentEnergyStepFromNine : Prop :=
  ∀ N : ℕ, 9 ≤ N →
    ActualMomentEnergyWindow N → ActualMomentEnergyWindow (N + 1)

/-- A scalar successor propagates the explicit cap-one windows to every later
degree. -/
theorem actualMomentEnergyWindow_of_step
    (hstep : ActualMomentEnergyStepFromNine) :
    ∀ N : ℕ, 9 ≤ N → ActualMomentEnergyWindow N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact actualMomentEnergyWindow_nine
  | succ N hN ih => exact hstep N hN ih

/-- All cap-one actual-moment windows from degree ten onward are equivalent to
literal native RH.  The all-order window family remains an explicit premise. -/
theorem ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH :
    (∀ N : ℕ, 10 ≤ N → ActualMomentEnergyWindow N) ↔
      _root_.RiemannHypothesis := by
  constructor
  · intro hWindows
    apply BERNSTEIN_UNIFORM_ENERGY_IMPLIES_RH 1 (by norm_num)
    intro N
    by_cases hN : N ≤ 9
    · exact actualBernsteinEnergy_le_one_through_nine N hN
    · have h10 : 10 ≤ N := by omega
      exact (actualMomentEnergyWindow_iff_energy_le_one N).1
        (hWindows N h10)
  · intro hRH N hN
    apply (actualMomentEnergyWindow_iff_energy_le_one N).2
    exact BERNSTEIN_ENERGY_LE_ONE_OF_ROW_POS
      actualNormalizedMoment actualNormalizedMoment_zero_unconditional N
      (fun j hj =>
        (canonical_actual_weights_nonnegative_iff_nativeRH.mpr hRH) N j hj)

/-- The W9-seeded scalar successor is itself an exact RH equivalence.  This is
the intended semantic target for a replacement finite checker. -/
theorem ACTUAL_MOMENT_ENERGY_STEP_FROM_NINE_IFF_NATIVE_RH :
    ActualMomentEnergyStepFromNine ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hstep
    apply ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH.mp
    intro N hN
    have h9 : 9 ≤ N := by omega
    exact actualMomentEnergyWindow_of_step hstep N h9
  · intro hRH N hN hCurrent
    apply (ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH.mpr hRH)
    omega

end SmollReemanian
