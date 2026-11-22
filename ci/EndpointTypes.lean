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

-- Support-only exact contracts for the unchanged forward-checker grammar.
example (W : W9Certificate.Forward.ForwardWitness) : W.check = false :=
  W9Certificate.Forward.ForwardWitness.check_false W

example : ¬ ∃ W : W9Certificate.Forward.ForwardWitness, W.check = true :=
  W9Certificate.Forward.no_accepted_forwardWitness

#check W9Certificate.Forward.ForwardWitness.check_false
#check W9Certificate.Forward.no_accepted_forwardWitness
-- Native strong-PNT arithmetic checkpoints with every premise explicit.
example (c X x : ℝ) (hc : 0 ≤ c) (hX : 1 ≤ X) (hXx : X ≤ x) :
    strongPNTDecay c x ≤ strongPNTDecay c X :=
  strongPNTDecay_antitone c X x hc hX hXx

example (D : StrongPNTExplicitBound) (X x : ℝ)
    (hstart : D.start ≤ X) (hXx : X ≤ x) :
    |Chebyshev.psi x - x| ≤
      (D.amplitude * strongPNTDecay D.rate X) * x :=
  D.error_le_frozen X x hstart hXx

example (a f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), a n * f n) =
      finitePrimeWeightSum a N * f N +
        ∑ n ∈ Finset.range N,
          finitePrimeWeightSum a n * (f n - f (n + 1)) :=
  finiteAbelSum a f N

example (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      ArithmeticFunction.vonMangoldt n * f n) =
      finitePrimeWeightSum (fun n => ArithmeticFunction.vonMangoldt n) N * f N +
        ∑ n ∈ Finset.range N,
          finitePrimeWeightSum (fun k => ArithmeticFunction.vonMangoldt k) n *
            (f n - f (n + 1)) :=
  finiteVonMangoldtAbel f N

-- The actual psi symbol is exactly the cumulative literal von-Mangoldt sum.
example (N : ℕ) :
    finitePrimeWeightSum (fun n => ArithmeticFunction.vonMangoldt n) N =
      Chebyshev.psi (N : ℝ) :=
  finiteVonMangoldtSum_eq_chebyshevPsi N

-- Finite real Abel summation, with derivative and integrability still visible.
example (f : ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
      f (n : ℝ) * ArithmeticFunction.vonMangoldt n) =
      f b * Chebyshev.psi b - f a * Chebyshev.psi a -
        ∫ t in Set.Ioc a b, deriv f t * Chebyshev.psi t :=
  literalPrimeAbelInterval f a b ha hab hdiff hint

-- An actual strong-PNT Big-O hypothesis, not a construction, yields the
-- explicit constants/threshold interface.
example (c : ℝ) (hc : 0 < c)
    (hBigO : Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ => x * strongPNTDecay c x)) :
    Nonempty StrongPNTExplicitBound :=
  strongPNTExplicitBound_of_bigO c hc hBigO

-- Exact finite integer-centered prime discrepancy:
example (N : ℕ) :
    finitePrimeWeightSum primeCenteredCoefficient N =
      primeChebyshevDiscrepancy N :=
  primeCenteredPartialSum N

-- Exact finite interval sum-minus-main-term, no PNT hypothesis.
example (f : ℕ → ℝ) (L M : ℕ) (hLM : L ≤ M) :
    (∑ n ∈ Finset.Ioc L M,
      ArithmeticFunction.vonMangoldt n * f n) -
    (∑ n ∈ Finset.Ioc L M, f n) =
      primeChebyshevDiscrepancy M * f M -
      primeChebyshevDiscrepancy L * f L +
      ∑ n ∈ Finset.Ico L M,
        primeChebyshevDiscrepancy n * (f n - f (n + 1)) :=
  finitePrimeWeightedErrorIoc f L M hLM

-- The strong-PNT estimate is visible as explicit data, not an added axiom.
example (D : StrongPNTExplicitBound) (X : ℝ) (N : ℕ)
    (hstart : D.start ≤ X) (hXN : X ≤ (N : ℝ)) :
    |primeChebyshevDiscrepancy N| ≤
      (D.amplitude * strongPNTDecay D.rate X) * (N : ℝ) :=
  primeChebyshevDiscrepancy_le_frozen D X N hstart hXN

-- The literal von-Mangoldt L-series is absolutely convergent near s=3/2.
example :
    LSeries.abscissaOfAbsConv actualVonMangoldtComplex <
      ((3 / 2 : ℂ).re) :=
  actualVonMangoldt_abscissa_lt_threeHalves

-- The all-orders logarithmically weighted prime series, no RH premise.
example (k : ℕ) :
    iteratedDeriv k (LSeries actualVonMangoldtComplex) (3 / 2 : ℂ) =
      (-1 : ℂ) ^ k *
        LSeries ((LSeries.logMul^[k]) actualVonMangoldtComplex)
          (3 / 2 : ℂ) :=
  actualVonMangoldt_LSeries_iteratedDeriv_threeHalves k

-- Pole-free xi factorization on the open right half-plane.
example {s : ℂ} (hs : 0 < s.re) :
    AWPIRH.xi s =
      (s / 2) * Complex.Gammaℝ s * riemannZeta₁ s :=
  xi_eq_s_div_two_mul_gammaR_mul_zetaOne_of_re_pos hs

-- W9 zero-free strip for the regularized zeta factor.
example {s : ℂ} (hre : 0 < s.re)
    (him : |s.im| ≤ (13 / 2 : ℝ)) :
    riemannZeta₁ s ≠ 0 :=
  riemannZetaOne_ne_zero_of_re_pos_of_abs_im_le hre him

-- Exact pole-removed prime continuation on Re(s)>1.
example {s : ℂ} (hs : 1 < s.re) :
    LSeries actualVonMangoldtComplex s - 1 / (s - 1) =
      regularizedPrimeLogDerivative s :=
  primePoleSubtraction_eq_regularized hs

-- Exact xi log-derivative decomposition on the W9 zero-free corridor.
example {s : ℂ} (hre : 0 < s.re)
    (him : |s.im| ≤ (13 / 2 : ℝ)) :
    logDeriv AWPIRH.xi s =
      1 / s + logDeriv Complex.Gammaℝ s -
        regularizedPrimeLogDerivative s :=
  xiLogDerivative_eq_archimedean_sub_regularized hre him

-- Literal theta shifted-anchor decomposition.
example :
    actualLogDerivative 1 =
      (1 / 2 : ℂ) *
        (1 / (3 / 2 : ℂ) +
          logDeriv Complex.Gammaℝ (3 / 2 : ℂ) -
          regularizedPrimeLogDerivative (3 / 2 : ℂ)) :=
  actualLogDerivative_one_eq_archimedean_sub_regularized

-- W9 zero-free data gives an exact prime-continuation disk crossing s=1.
example :
    AnalyticOnNhd ℂ regularizedPrimeLogDerivative
      (Metric.ball (3 / 2 : ℂ) (5 / 4 : ℝ)) :=
  regularizedPrimeLogDerivative_analyticOnNhd_ball_threeHalves

-- Every center derivative is the exact Taylor sum of shifted prime derivatives.
example (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n)
              regularizedPrimeLogDerivative (3 / 2 : ℂ)))
      (iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)) :=
  regularizedPrimeLogDerivative_centerTaylor_hasSum n

-- Radius-three W9 contour produces exponentially decaying center control.
example (C : ℝ) (hC0 : 0 ≤ C)
    (hC : RegularizedPrimeSphereBoundThree C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)‖ ≤
      ((n.factorial : ℝ) * C / (3 : ℝ) ^ n) *
        (3 / 2 : ℝ) ^ (n + 1) :=
  regularizedPrime_center_deriv_bound_radiusThree C hC0 hC n
