import SmollReemanian

set_option autoImplicit false
noncomputable section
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

-- Support-only exact contracts for the unchanged forward-checker grammar.
example (W : W9Certificate.Forward.ForwardWitness) : W.check = false :=
  W9Certificate.Forward.ForwardWitness.check_false W

example : ¬ ∃ W : W9Certificate.Forward.ForwardWitness, W.check = true :=
  W9Certificate.Forward.no_accepted_forwardWitness

#check W9Certificate.Forward.ForwardWitness.check_false
#check W9Certificate.Forward.no_accepted_forwardWitness

-- Exact semantic Strong-PNT handoff.
example (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : StrongPNTWindowFit D N) :
    ActualMomentEnergyWindow N :=
  actualMomentEnergyWindow_of_strongPNTWindowFit D N hfit

example (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTBernsteinContraction D hcontract

-- Quantitative telescoping margin input.
example (D : StrongPNTMomentEnclosure) (N : ℕ) :
    StrongPNTWindowFit D N ↔ 0 ≤ strongPNTFitMargin D N :=
  strongPNTWindowFit_iff_margin_nonneg D N

example (D : StrongPNTMomentEnclosure) (start : ℕ) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D start A) :
    ∀ N : ℕ, start ≤ N →
      strongPNTReserve A N ≤ strongPNTFitMargin D N :=
  strongPNTFitMargin_lower_bound_of_telescoping D start A hcontract

example (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTTelescopingFromTen D A hcontract

example (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    _root_.RiemannHypothesis :=
  C.nativeRH_of_checkedTailPacket D hcheck hsound

example : StrongPNTTailPacket.unitReserve.check = true :=
  StrongPNTTailPacket.unitReserve_check

example : StrongPNTTailPacket.rejectedZeroDenominator.check = false :=
  StrongPNTTailPacket.rejectedZeroDenominator_check

-- Finite spectral set plus geometric Strong-PNT tail.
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

example (D : StrongPNTSpectralTailData) : StrongPNTMomentEnclosure :=
  D.toMomentEnclosure

example (D : StrongPNTSpectralTailData) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D.toMomentEnclosure 10 A) :
    _root_.RiemannHypothesis :=
  D.nativeRH_of_spectralTail_telescoping A hcontract

-- The finite dual-channel envelope is sound and tightens under list extension.
example (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ actualNormalizedMoment N :=
  dualMomentLower_le_actual snapshots N

example (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    actualNormalizedMoment N ≤ dualMomentUpper snapshots N :=
  actual_le_dualMomentUpper snapshots N

example (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentLower snapshots N ≤ dualMomentLower (s :: snapshots) N :=
  dualMomentLower_le_cons snapshots s N

example (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentUpper (s :: snapshots) N ≤ dualMomentUpper snapshots N :=
  dualMomentUpper_cons_le snapshots s N

example (snapshots : List (Finset ActualPairIndex)) :
    StrongPNTMomentEnclosure :=
  dualMomentEnclosure snapshots

-- The final theorem is conditional on all post-W9 fits; no semantic
-- uniform recurrence is inferred from a finite list of prefixes.
example (snapshots : List (Finset ActualPairIndex))
    (hfits : StrongPNTAllWindowFits (dualMomentEnclosure snapshots)) :
    _root_.RiemannHypothesis :=
  nativeRH_of_dualMomentEnclosure_fits snapshots hfits

-- An exact finite binomial radius bounds the difference of two Bernstein weights.
example (u a e : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N)
    (h : ∀ k : ℕ, k ≤ N → |u k - a k| ≤ e k) :
    |bernsteinWeight u N j - bernsteinWeight a N j| ≤
      bernsteinMomentError e N j :=
  bernsteinWeight_error_of_prefix u a e N j hj h

example (D : StrongPNTMomentEnclosure) (N : ℕ) :
    bernsteinEnergy actualNormalizedMoment N ≤
      finiteRowEnergyUpper D.approximation D.error N :=
  actualBernsteinEnergy_le_finiteRowEnergyUpper D N

example (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : finiteRowEnergyUpper D.approximation D.error N ≤ 1) :
    ActualMomentEnergyWindow N :=
  actualMomentEnergyWindow_of_finiteRowUpper D N hfit

example (D : StrongPNTMomentEnclosure)
    (hfits : ∀ N : ℕ, 10 ≤ N →
      finiteRowEnergyUpper D.approximation D.error N ≤ 1) :
    _root_.RiemannHypothesis :=
  nativeRH_of_all_finiteRowUpper D hfits

-- Exact geometric binomial specialization, not a generic worst-case error.
example (rho : ℝ) (N j : ℕ) :
    bernsteinMomentError (geometricMomentError rho) N j =
      (Nat.choose N j : ℝ) * rho ^ (j + 1) *
        (1 + rho) ^ (N - j) :=
  bernsteinMomentError_geometric rho N j

example (rho : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      bernsteinMomentError (geometricMomentError rho) N j) =
        rho * (1 + 2 * rho) ^ N :=
  sum_bernsteinMomentError_geometric rho N

example (s : Finset ActualPairIndex) (N : ℕ) :
    bernsteinEnergy actualNormalizedMoment N ≤
      geometricFiniteRowEnergyUpper
        (coneMomentEnclosure s).approximation (coneResidualBound s) N :=
  actualBernsteinEnergy_le_geometricFiniteRowEnergyUpper s N

example (s : Finset ActualPairIndex) (N : ℕ)
    (hfit : geometricFiniteRowEnergyUpper
        (coneMomentEnclosure s).approximation (coneResidualBound s) N ≤ 1) :
    ActualMomentEnergyWindow N :=
  actualMomentEnergyWindow_of_geometricFiniteRowUpper s N hfit

-- Every finite lower-mass witness gives a scalar majorant for the true
-- total Bernstein coefficient error, without a zero-completeness input.
example (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      bernsteinMomentError (coneMomentEnclosure s).error N j) ≤
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ N :=
  coneBernsteinTotalError_le_finiteMassMajorant s lower hlower N

-- The packet's concrete fields contain only finite rational data.
example (C : RationalRowPacket)
    (hcheck : C.check = true) :
    C.rowUpper + C.tail ≤ C.target :=
  C.check_arithmetic hcheck

example (C : RationalRowPacket) (s : Finset ActualPairIndex)
    (hbox : C.NominalSound s) :
    rowVariation (coneMomentEnclosure s).approximation C.degree ≤
      (C.rowUpper : ℝ) :=
  C.nominalVariation_le_rowUpper s hbox

-- Crucially, the Boolean alone does not claim soundness of the
-- numerical approximations of actual canonical zero data.
example (C : RationalRowPacket)
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (hnominal : C.NominalSound s)
    (htail :
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ C.degree ≤
          (C.tail : ℝ))
    (hcheck : C.check = true) :
    actualVariation C.degree ≤ (C.target : ℝ) :=
  C.actualVariation_le_target_of_check s lower hlower hnominal htail hcheck

example (h : CofinalSoundRationalRowPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_cofinalSoundRationalRowPackets h

-- This combined checker evaluates only finite rational row and mass data.
-- Actual spectral node mass and coefficient soundness remain premises.
example (C : RationalMassPacket) (hcheck : C.check = true) :
    0 ≤ C.massRadius ∧
      C.massRadius * (1 + 2 * C.massRadius) ^ C.base.degree ≤
        C.base.tail :=
  C.check_numeric hcheck

example (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hcheck : C.check = true) :
    coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
        (C.base.tail : ℝ) :=
  C.true_geometric_tail_le_checked s hMass hcheck

example (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.check = true) :
    actualVariation C.base.degree ≤ (C.base.target : ℝ) :=
  C.actualVariation_le_target_of_check s hMass hNominal hcheck

-- Exact finite rational check and intentionally conditional global endpoint.
example : arithmeticZeroPacket.check = true :=
  arithmeticZeroPacket_check

example (h : CofinalSoundRationalMassPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_cofinalSoundRationalMassPackets h
