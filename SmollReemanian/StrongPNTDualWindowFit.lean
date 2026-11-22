import SmollReemanian.StrongPNTDualEnvelopes
import Mathlib.Tactic.Linarith

/-!
# Dual endpoint containment and refinement-stable Bernstein windows

Each finite spectral prefix encloses the unchanged actual normalized xi
moment. The intersection of finitely many such enclosures is an interval.
A convex absolute-value bound on the two interval endpoints therefore
certifies the exact quadratic Bernstein energy window.

Adding another valid prefix can only decrease the endpoint norm and hence
preserves any previously established energy-window fit.

This is conditional support infrastructure: it does not prove that an
explicit finite list fits all post-W9 windows, nor construct a computable
prime/zero certificate. No local Lean or Lake execution is permitted.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- The absolute value of an affine function on an interval is bounded by
the larger absolute value at the two endpoints. -/
theorem abs_shift_le_max_endpoints
    (a x b c : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    |x + c| ≤ max (|a + c|) (|b + c|) := by
  have ha := (abs_le.mp (le_refl (|a + c|))).1
  have hb := (abs_le.mp (le_refl (|b + c|))).2
  have hmaxa : |a + c| ≤ max (|a + c|) (|b + c|) :=
    le_max_left _ _
  have hmaxb : |b + c| ≤ max (|a + c|) (|b + c|) :=
    le_max_right _ _
  apply abs_le.mpr
  constructor <;> linarith

/-- The maximal deviation from the true quadratic center over the finite
two-sided enclosure. It is a nonnegative exact real quantity. -/
def dualEndpointRadius
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) : ℝ :=
  max
    (|dualMomentLower snapshots N + actualMomentWindowCenter N|)
    (|dualMomentUpper snapshots N + actualMomentWindowCenter N|)

theorem dualEndpointRadius_nonneg
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    0 ≤ dualEndpointRadius snapshots N := by
  unfold dualEndpointRadius
  exact (abs_nonneg _).trans (le_max_left _ _)

/-- Refining the dual enclosure by any further finite spectral prefix
cannot increase its maximal deviation from the quadratic center. -/
theorem dualEndpointRadius_cons_le
    (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualEndpointRadius (s :: snapshots) N ≤
      dualEndpointRadius snapshots N := by
  have hlow : dualMomentLower snapshots N ≤
      dualMomentLower (s :: snapshots) N :=
    dualMomentLower_le_cons snapshots s N
  have hhigh : dualMomentUpper (s :: snapshots) N ≤
      dualMomentUpper snapshots N :=
    dualMomentUpper_cons_le snapshots s N
  have hlowhigh : dualMomentLower (s :: snapshots) N ≤
      dualMomentUpper snapshots N :=
    (dualMomentLower_le_actual (s :: snapshots) N).trans
      (actual_le_dualMomentUpper snapshots N)
  have hhighlow : dualMomentLower snapshots N ≤
      dualMomentUpper (s :: snapshots) N :=
    (dualMomentLower_le_actual snapshots N).trans
      (actual_le_dualMomentUpper (s :: snapshots) N)
  have hl := abs_shift_le_max_endpoints
    (dualMomentLower snapshots N)
    (dualMomentLower (s :: snapshots) N)
    (dualMomentUpper snapshots N)
    (actualMomentWindowCenter N) hlow hlowhigh
  have hu := abs_shift_le_max_endpoints
    (dualMomentLower snapshots N)
    (dualMomentUpper (s :: snapshots) N)
    (dualMomentUpper snapshots N)
    (actualMomentWindowCenter N) hhighlow hhigh
  unfold dualEndpointRadius
  exact max_le hl hu

/-- A two-sided endpoint-only certificate for the actual Bernstein cap-one
window; this requires no hypothetical full moment realization. -/
def DualEndpointWindowFit
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) : Prop :=
  actualMomentWindowCoeff N * (dualEndpointRadius snapshots N) ^ 2 ≤
    actualMomentWindowSlack N

/-- A valid dual endpoint fit implies the actual moment is within the
exact Bernstein energy window at this degree. -/
theorem actualMomentEnergyWindow_of_dualEndpointWindowFit
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ)
    (hfit : DualEndpointWindowFit snapshots N) :
    ActualMomentEnergyWindow N := by
  have hbound : |actualNormalizedMoment N + actualMomentWindowCenter N| ≤
      dualEndpointRadius snapshots N := by
    have h := abs_shift_le_max_endpoints
      (dualMomentLower snapshots N) (actualNormalizedMoment N)
      (dualMomentUpper snapshots N) (actualMomentWindowCenter N)
      (dualMomentLower_le_actual snapshots N)
      (actual_le_dualMomentUpper snapshots N)
    exact h
  have hsq : |actualNormalizedMoment N + actualMomentWindowCenter N| ^ 2 ≤
      (dualEndpointRadius snapshots N) ^ 2 := by
    simpa only [pow_two] using
      (mul_self_le_mul_self
        (abs_nonneg (actualNormalizedMoment N + actualMomentWindowCenter N))
        hbound)
  have hcoeff : 0 ≤ actualMomentWindowCoeff N :=
    (bernsteinLeadingCoeff_energy_pos N).le
  have hwindow : actualMomentWindowCoeff N *
      (actualNormalizedMoment N + actualMomentWindowCenter N) ^ 2 ≤
        actualMomentWindowSlack N := by
    calc
      _ = actualMomentWindowCoeff N *
          |actualNormalizedMoment N + actualMomentWindowCenter N| ^ 2 := by
            rw [sq_abs]
      _ ≤ actualMomentWindowCoeff N * (dualEndpointRadius snapshots N) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hcoeff
      _ ≤ _ := hfit
  simpa only [ActualMomentEnergyWindow, actualMomentWindowCoeff,
    actualMomentWindowCenter, actualMomentWindowSlack] using hwindow

/-- Once a double certificate fits the quadratic window, adding a valid
spectral prefix preserves its fit. -/
theorem dualEndpointWindowFit_cons
    (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ)
    (hfit : DualEndpointWindowFit snapshots N) :
    DualEndpointWindowFit (s :: snapshots) N := by
  have hnonneg : 0 ≤ dualEndpointRadius (s :: snapshots) N :=
    dualEndpointRadius_nonneg (s :: snapshots) N
  have hradius := dualEndpointRadius_cons_le snapshots s N
  have hsq : (dualEndpointRadius (s :: snapshots) N) ^ 2 ≤
      (dualEndpointRadius snapshots N) ^ 2 := by
    simpa only [pow_two] using
      (mul_self_le_mul_self hnonneg hradius)
  have hcoeff : 0 ≤ actualMomentWindowCoeff N :=
    (bernsteinLeadingCoeff_energy_pos N).le
  unfold DualEndpointWindowFit at hfit ⊢
  exact (mul_le_mul_of_nonneg_left hsq hcoeff).trans hfit

/-- Every post-W9 dual endpoint fit closes the conditional actual RH
criterion. The all-order fit remains an explicit premise. -/
theorem nativeRH_of_all_dualEndpointWindowFits
    (snapshots : List (Finset ActualPairIndex))
    (hfits : ∀ N : ℕ, 10 ≤ N → DualEndpointWindowFit snapshots N) :
    _root_.RiemannHypothesis := by
  apply ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH.mp
  intro N hN
  exact actualMomentEnergyWindow_of_dualEndpointWindowFit snapshots N
    (hfits N hN)

end SmollReemanian
