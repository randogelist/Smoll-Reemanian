import W9Certificate.Forward.CutoffEightFlux
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive probability realizations and the actual flux interface

A realization is a genuine probability measure on the real line, concentrated
on `[0,1]`, whose ordinary moments agree with the prescribed sequence at every
order.  Integrability is derived from the support bound; it is not a field of
the realization.  No realization of the actual sequence is constructed here.

The finite W9 arithmetic acceptance and finite Bernstein prefix are not used
as substitutes for the all-order `moment` field.  The final RH theorem keeps
the positive realization as an explicit argument.

Prepared by static inspection for external cached verification only.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MeasureTheory

namespace SmollReemanian

open RH_HilbertLimit

/-- A probability measure realizing every ordinary moment on the unit interval.
This is infinite semantic data, not a finite checker certificate. -/
structure PositiveRealization (u : ℕ → ℝ) where
  measure : Measure ℝ
  probability : IsProbabilityMeasure measure
  unitInterval : ∀ᵐ x ∂measure, x ∈ Set.Icc (0 : ℝ) 1
  moment : ∀ n : ℕ, (∫ x, x ^ n ∂measure) = u n

namespace PositiveRealization

variable {u : ℕ → ℝ}

instance instIsProbabilityMeasure (R : PositiveRealization u) :
    IsProbabilityMeasure R.measure := R.probability

/-- Probability normalization fixes moment zero only. -/
theorem moment_zero (R : PositiveRealization u) : u 0 = 1 := by
  simpa using (PositiveRealization.moment R 0).symm

/-- Every power is integrable because its norm is at most one almost everywhere. -/
theorem integrable_pow (R : PositiveRealization u) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) R.measure := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (continuous_id.pow n).aestronglyMeasurable
  · filter_upwards [PositiveRealization.unitInterval R] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 n)]
    have hbound : ∀ k : ℕ, x ^ k ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]
          calc
            x ^ k * x ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx.1
            _ ≤ 1 := by simpa using hx.2
    exact hbound n

/-- Every real polynomial is integrable for a positive realization. -/
theorem integrable_polynomial (R : PositiveRealization u) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => Polynomial.eval x p) R.measure := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      apply Integrable.congr (hp.add hq)
      filter_upwards with x
      simp [Polynomial.eval_add]
  | monomial n c =>
      simpa only [Polynomial.eval_monomial] using
        (integrable_pow R n).const_mul c

/-- All-order ordinary moment calibration extends to every polynomial. -/
theorem integral_polynomial (R : PositiveRealization u) (p : Polynomial ℝ) :
    (∫ x, Polynomial.eval x p ∂R.measure) = momentFunctional u p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add,
        integral_add (integrable_polynomial R p) (integrable_polynomial R q),
        map_add, hp, hq]
  | monomial n c =>
      simp only [Polynomial.eval_monomial, integral_const_mul,
        PositiveRealization.moment R, momentFunctional_monomial]

/-- The calibrated functional is nonnegative on polynomials nonnegative on `[0,1]`. -/
theorem momentFunctional_nonneg_of_nonneg (R : PositiveRealization u)
    (p : Polynomial ℝ)
    (hp : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Polynomial.eval x p) :
    0 ≤ momentFunctional u p := by
  rw [← integral_polynomial R p]
  apply integral_nonneg_of_ae
  filter_upwards [PositiveRealization.unitInterval R] with x hx
  exact hp x hx

/-- The Bernstein weights are the integrals of their nonnegative basis polynomials. -/
theorem bernstein_integral (R : PositiveRealization u) (N j : ℕ) :
    (∫ x, (N.choose j : ℝ) * x ^ j * (1 - x) ^ (N - j) ∂R.measure) =
      bernsteinWeight u N j := by
  have h := integral_polynomial R (bernsteinPolynomial ℝ N j)
  rw [momentFunctional_bernsteinPolynomial] at h
  simpa [bernsteinPolynomial] using h

/-- A single positive realization supplies every Bernstein row sign. -/
theorem bernsteinWeight_nonneg (R : PositiveRealization u) (N j : ℕ) :
    0 ≤ bernsteinWeight u N j := by
  rw [← bernstein_integral R N j]
  apply integral_nonneg_of_ae
  filter_upwards [PositiveRealization.unitInterval R] with x hx
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (N.choose j)) (pow_nonneg hx.1 j))
    (pow_nonneg (sub_nonneg.mpr hx.2) (N - j))

/-- Positive adjacent child weights have zero weighted triangle defect. -/
theorem cancellationDefect_eq_zero (R : PositiveRealization u)
    (n j : ℕ) (hj : j ≤ n) : cancellationDefect u n j = 0 := by
  have hjR : (j : ℝ) ≤ n := by exact_mod_cast hj
  have ha : 0 ≤ (n : ℝ) + 1 - j := by linarith
  have hb : 0 ≤ (j : ℝ) + 1 := by positivity
  have hleft := bernsteinWeight_nonneg R (n + 1) j
  have hright := bernsteinWeight_nonneg R (n + 1) (j + 1)
  unfold cancellationDefect
  rw [abs_of_nonneg hleft, abs_of_nonneg hright,
    abs_of_nonneg (add_nonneg (mul_nonneg ha hleft) (mul_nonneg hb hright))]
  ring

/-- The elementary variance restriction needed by the finite-prefix counterexample. -/
theorem mean_square_le_second (R : PositiveRealization u) : (u 1) ^ 2 ≤ u 2 := by
  let p : Polynomial ℝ :=
    Polynomial.monomial 2 1 + Polynomial.monomial 1 (-2 * u 1) +
      Polynomial.monomial 0 ((u 1) ^ 2)
  have hp : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Polynomial.eval x p := by
    intro x _hx
    have heq : Polynomial.eval x p = (x - u 1) ^ 2 := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_monomial, pow_one, pow_zero]
      ring
    rw [heq]
    exact sq_nonneg _
  have h := momentFunctional_nonneg_of_nonneg R p hp
  simp only [p, map_add, momentFunctional_monomial] at h
  rw [moment_zero R] at h
  nlinarith

end PositiveRealization

/-- The all-order positive realization obligation for the unchanged actual xi moments. -/
abbrev ActualPositiveRealization := PositiveRealization actualNormalizedMoment

/-- Actual row positivity follows from the explicit realization premise. -/
theorem actualWeight_nonneg_of_realization (R : ActualPositiveRealization) (N j : ℕ) :
    0 ≤ actualWeight N j :=
  PositiveRealization.bernsteinWeight_nonneg R N j

/-- A positive actual realization gives the zero-budget, zero-flux inequality at every row. -/
theorem actual_fluxGood_zero_of_realization (R : ActualPositiveRealization) (n : ℕ) :
    W9Certificate.Forward.FluxGood 0 (fun _ _ => 0) n := by
  constructor
  · intro j hj
    rw [PositiveRealization.cancellationDefect_eq_zero R n j hj]
    simp
  · simp

/-- The uniform successor is obtained after, and conditional on, actual realization. -/
theorem actual_fluxStepFromEight_zero_of_realization (R : ActualPositiveRealization) :
    W9Certificate.Forward.FluxStepFromEight 0 (fun _ _ => 0) := by
  intro n _hn _hgood
  exact actual_fluxGood_zero_of_realization R (n + 1)

/-- Conditional native RH endpoint through the existing W9 cutoff-eight flux adapter.
The actual realization argument remains visible; none is constructed here. -/
theorem nativeRH_of_positiveRealization (R : ActualPositiveRealization) :
    _root_.RiemannHypothesis := by
  exact W9Certificate.Forward.nativeRH_of_anchor_and_step 0 (fun _ _ => 0)
    (by intro j; rfl) (actual_fluxStepFromEight_zero_of_realization R)

end SmollReemanian
