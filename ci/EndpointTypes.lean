import SmollReemanian

set_option autoImplicit false
open scoped BigOperators
open SmollReemanian RH_HilbertLimit

-- These examples force the actual contracts independently of printed names.
example (R : ActualPositiveRealization) : _root_.RiemannHypothesis :=
  nativeRH_of_positiveRealization R

example (R : ActualPositiveRealization) :
    W9Certificate.Forward.FluxStepFromEight 0 (fun _ _ => 0) :=
  actual_fluxStepFromEight_zero_of_realization R

example (R : ActualPositiveRealization) (n : ℕ) :
    W9Certificate.Forward.FluxGood 0 (fun _ _ => 0) n :=
  actual_fluxGood_zero_of_realization R n

example (w : W9Certificate.Forward.ForwardWitness)
    (h : w.check = true) : _root_.RiemannHypothesis :=
  nativeRH_of_checkedWitness w h

example : W9Certificate.check W9Certificate.w9 = true :=
  finiteSeedAccepted

example : ¬ Nonempty (PositiveRealization hypergeomNine) :=
  hypergeomNine_no_positiveRealization

example (u : ℕ → ℝ) :
    gridMoment u 9 2 - u 2 = (u 1 - u 2) / 9 :=
  gridNine_second_gap u

example (u : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1), fallingNat j k * bernsteinWeight u N j) =
      fallingNat N k * u k :=
  bernstein_factorial_calibration u N k hk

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


-- Independent type contracts for the strict checker no-go result.
-- They concern the current raw certificate grammar, not the RH proposition.
example (C : W9Certificate.Forward.NativeArithmeticCertificate)
    (g : W9Certificate.Forward.GeneratorExpr) :
    C.checkAgainst g (W9Certificate.Forward.generatedLocalGoal g) = false :=
  W9Certificate.Forward.NativeArithmeticCertificate.generatedLocalGoal_check_eq_false C g

example (W : W9Certificate.Forward.ForwardWitness) :
    W.check = false :=
  W9Certificate.Forward.ForwardWitness.current_check_eq_false W

example : ¬ ∃ W : W9Certificate.Forward.ForwardWitness, W.check = true :=
  W9Certificate.Forward.no_current_checkedForwardWitness
