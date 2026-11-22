import SmollReemanian

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory
open SmollReemanian RH_HilbertLimit

-- These examples force the actual contracts independently of printed names.

-- 01: all-order positive realization and its elementary consequence.
example {u : ℕ → ℝ} (R : PositiveRealization u) : u 0 = 1 :=
  PositiveRealization.moment_zero R

example {u : ℕ → ℝ} (R : PositiveRealization u) :
    (u 1) ^ 2 ≤ u 2 :=
  PositiveRealization.mean_square_le_second R

-- 02: exact Bernstein integral identity.
example {u : ℕ → ℝ} (R : PositiveRealization u) (N j : ℕ) :
    (∫ x, (N.choose j : ℝ) * x ^ j * (1 - x) ^ (N - j) ∂R.measure) =
      bernsteinWeight u N j :=
  PositiveRealization.bernstein_integral R N j

-- 03: every Bernstein weight is nonnegative.
example {u : ℕ → ℝ} (R : PositiveRealization u) (N j : ℕ) :
    0 ≤ bernsteinWeight u N j :=
  PositiveRealization.bernsteinWeight_nonneg R N j

-- 04: every cancellation defect vanishes.
example {u : ℕ → ℝ} (R : PositiveRealization u) (n j : ℕ) (hj : j ≤ n) :
    cancellationDefect u n j = 0 :=
  PositiveRealization.cancellationDefect_eq_zero R n j hj

-- 05--07: actual realization reaches flux, the successor, and literal native RH.
example (R : ActualPositiveRealization) (n : ℕ) :
    W9Certificate.Forward.FluxGood 0 (fun _ _ => 0) n :=
  actual_fluxGood_zero_of_realization R n

example (R : ActualPositiveRealization) :
    W9Certificate.Forward.FluxStepFromEight 0 (fun _ _ => 0) :=
  actual_fluxStepFromEight_zero_of_realization R

example (R : ActualPositiveRealization) : _root_.RiemannHypothesis :=
  nativeRH_of_positiveRealization R

-- Existing raw checker and actual-flux callers keep their assumptions explicit.
example (w : W9Certificate.Forward.ForwardWitness)
    (h : w.check = true) : _root_.RiemannHypothesis :=
  nativeRH_of_checkedWitness w h

example (K : ℕ) (H : ℕ → ℕ → ℝ)
    (anchor : ∀ j, H 8 j = 0)
    (step : W9Certificate.Forward.FluxStepFromEight K H) :
    _root_.RiemannHypothesis :=
  nativeRH_of_actualFlux K H anchor step

example : W9Certificate.check W9Certificate.w9 = true :=
  finiteSeedAccepted

example :
    W9Certificate.Forward.ForwardWitness.rejectedZeroWitness.check = false :=
  legacyZeroPacketRejected

-- 08: exact falling-factorial calibration.
example (u : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1), fallingNat j k * bernsteinWeight u N j) =
      fallingNat N k * u k :=
  bernstein_factorial_calibration u N k hk

-- 09: exact degree-nine first and second ordinary moments.
example (u : ℕ → ℝ) : gridMoment u 9 1 = u 1 :=
  gridNine_first_moment u

example (u : ℕ → ℝ) :
    gridMoment u 9 2 = (8 / 9 : ℝ) * u 2 + (1 / 9 : ℝ) * u 1 :=
  gridNine_second_moment u

example (u : ℕ → ℝ) :
    gridMoment u 9 2 - u 2 = (u 1 - u 2) / 9 :=
  gridNine_second_gap u

example (u : ℕ → ℝ) :
    gridMoment u 9 2 = u 2 ↔ u 1 = u 2 :=
  gridNine_second_exact_iff u

-- 10: degree-ten freedom and its exact coarsening kernel.
example (u : ℕ → ℝ) (ε : ℝ) (N j : ℕ)
    (hN : N ≤ 9) (hj : j ≤ N) :
    bernsteinWeight (perturbTenth u ε) N j = bernsteinWeight u N j :=
  perturbTenth_preserves_rows u ε N j hN hj

example (u : ℕ → ℝ) (ε : ℝ) (j : ℕ) (hj : j ≤ 10) :
    bernsteinWeight (perturbTenth u ε) 10 j =
      bernsteinWeight u 10 j + ε * degreeTenKernel j :=
  perturbTenth_degree_ten u ε j hj

example : degreeTenKernel 0 = 1 :=
  degreeTenKernel_zero

example (j : ℕ) (hj : j ≤ 9) :
    ((10 : ℝ) - j) * degreeTenKernel j +
      ((j : ℝ) + 1) * degreeTenKernel (j + 1) = 0 :=
  degreeTenKernel_coarsening j hj

example (f : ℕ → ℝ) (ε : ℝ) (j : ℕ) (hj : j ≤ 9) :
    coarsenNine (fun k => f k + ε * degreeTenKernel k) j = coarsenNine f j :=
  coarsenNine_add_kernel f ε j hj

-- 11: the complete finite degree-nine positive prefix.
example (j : ℕ) (hj : j ≤ 9) :
    bernsteinWeight hypergeomNine 9 j = if j = 4 then 1 else 0 :=
  hypergeomNine_row_nine j hj

example (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N) :
    0 ≤ bernsteinWeight hypergeomNine N j :=
  hypergeomNine_rows_nonneg N j hN hj

example (N : ℕ) (hN : N ≤ 9) :
    rowVariation hypergeomNine N = 1 :=
  hypergeomNine_rows_variation_one N hN

-- 12: negative variance excludes any all-order positive realization.
example :
    hypergeomNine 2 - (hypergeomNine 1) ^ 2 = (-5 / 162 : ℝ) :=
  hypergeomNine_negative_variance

example : ¬ Nonempty (PositiveRealization hypergeomNine) :=
  hypergeomNine_no_positiveRealization

example :
    ¬ (∀ u : ℕ → ℝ, u 0 = 1 →
      (∀ N j : ℕ, N ≤ 9 → j ≤ N → 0 ≤ bernsteinWeight u N j) →
      Nonempty (PositiveRealization u)) :=
  finite_prefix_does_not_imply_positiveRealization

#check W9Certificate.w9_accepted
#check W9Certificate.actualWeight_nonneg
#check W9Certificate.cancellation_eq_zero
#check W9Certificate.Forward.nativeRH_of_anchor_and_step
#check W9Certificate.Forward.ForwardWitness.nativeRH_of_check
#check SmollReemanian.PositiveRealization.moment_zero
#check SmollReemanian.PositiveRealization.integrable_pow
#check SmollReemanian.PositiveRealization.integrable_polynomial
#check SmollReemanian.PositiveRealization.integral_polynomial
#check SmollReemanian.PositiveRealization.bernstein_integral
#check SmollReemanian.PositiveRealization.bernsteinWeight_nonneg
#check SmollReemanian.PositiveRealization.cancellationDefect_eq_zero
#check SmollReemanian.PositiveRealization.mean_square_le_second
#check SmollReemanian.actualWeight_nonneg_of_realization
#check SmollReemanian.actual_fluxGood_zero_of_realization
#check SmollReemanian.actual_fluxStepFromEight_zero_of_realization
#check SmollReemanian.nativeRH_of_positiveRealization
#check SmollReemanian.bernstein_factorial_calibration
#check SmollReemanian.gridNine_first_moment
#check SmollReemanian.gridNine_second_moment
#check SmollReemanian.gridNine_second_gap
#check SmollReemanian.gridNine_second_exact_iff
#check SmollReemanian.perturbTenth_preserves_rows
#check SmollReemanian.perturbTenth_degree_ten
#check SmollReemanian.degreeTenKernel_zero
#check SmollReemanian.degreeTenKernel_coarsening
#check SmollReemanian.coarsenNine_add_kernel
#check SmollReemanian.hypergeomNine_row_nine
#check SmollReemanian.hypergeomNine_rows_nonneg
#check SmollReemanian.hypergeomNine_rows_variation_one
#check SmollReemanian.hypergeomNine_negative_variance
#check SmollReemanian.hypergeomNine_negative_square
#check SmollReemanian.hypergeomNine_no_positiveRealization
#check SmollReemanian.finite_prefix_does_not_imply_positiveRealization
#check SmollReemanian.CheckedWitness.nativeRH
#check SmollReemanian.nativeRH_of_checkedWitness
#check SmollReemanian.nativeRH_of_actualFlux
#check SmollReemanian.finiteSeedAccepted
#check SmollReemanian.legacyZeroPacketRejected

-- B-tier finite quadratic Bernstein energy: independent exact-type contracts.
-- These are unconditional algebraic identities for arbitrary real arrays.
example (s : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ)
    (hC : 0 < coeffEnergy s c) :
    affineEnergy s a c t =
      (baseEnergy s a - crossEnergy s a c ^ 2 / coeffEnergy s c) +
      coeffEnergy s c * (t + crossEnergy s a c / coeffEnergy s c) ^ 2 :=
  BERNSTEIN_ENERGY_WINDOW_GENERAL s a c t hC

example (s : Finset ℕ) (a c : ℕ → ℝ)
    (hC : 0 < coeffEnergy s c) :
    0 ≤ baseEnergy s a - crossEnergy s a c ^ 2 / coeffEnergy s c :=
  BERNSTEIN_ENERGY_MIN_NONNEG s a c hC

example (s : Finset ℕ) (a c : ℕ → ℝ) (t cap : ℝ)
    (hC : 0 < coeffEnergy s c) :
    affineEnergy s a c t ≤ cap ↔
      coeffEnergy s c * (t + crossEnergy s a c / coeffEnergy s c) ^ 2 ≤
        cap - (baseEnergy s a - crossEnergy s a c ^ 2 / coeffEnergy s c) :=
  BERNSTEIN_ENERGY_WINDOW_IFF s a c t cap hC

#check SmollReemanian.affineEnergy_expand
#check SmollReemanian.BERNSTEIN_ENERGY_WINDOW_GENERAL
#check SmollReemanian.BERNSTEIN_ENERGY_MIN_NONNEG
#check SmollReemanian.BERNSTEIN_ENERGY_WINDOW_IFF
#check SmollReemanian.bernsteinEnergyWindowProxy

-- New exact one-free-moment finite bridge; no RH hypothesis or analytic cap.
example (u : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) (t : ℝ) :
    RH_HilbertLimit.bernsteinWeight
        (fun k => if k = N then t else u k) N j =
      nextBernsteinBaseline u N j + bernsteinLeadingCoeff N j * t :=
  bernsteinWeight_overwriteNth u N j hj t

example (u : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    bernsteinQuadraticEnergy (fun k => if k = N then t else u k) N =
      bernsteinEnergyWindowProxy u N t :=
  bernsteinQuadraticEnergy_overwriteNth u N t

example (N : ℕ) :
    0 < coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) :=
  bernsteinLeadingCoeff_energy_pos N

#check SmollReemanian.bernsteinQuadraticEnergy_eq_proxy
#check SmollReemanian.BERNSTEIN_NTH_MOMENT_ENERGY_IDENTITY
#check SmollReemanian.BERNSTEIN_NTH_MOMENT_WINDOW_IFF

-- Exact degree-ten xi energy characterization, with no admitted cap.
example :
    coeffEnergy (Finset.range 11) (bernsteinLeadingCoeff 10) = (184756 : ℝ) :=
  bernsteinLeadingCoeff_energy_ten

example : 0 ≤ actualDegreeTenBase - actualDegreeTenCross ^ 2 / 184756 :=
  actualDegreeTenMin_nonneg

example (cap : ℝ) :
    bernsteinQuadraticEnergy actualNormalizedMoment 10 ≤ cap ↔
      (184756 : ℝ) * (actualNormalizedMoment 10 +
        actualDegreeTenCross / 184756) ^ 2 ≤
      cap - (actualDegreeTenBase - actualDegreeTenCross ^ 2 / 184756) :=
  BERNSTEIN_ENERGY_WINDOW_ACTUAL_TEN cap
