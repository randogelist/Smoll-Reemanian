import SmollReemanian.StrongPNTDualEnvelopes
import Mathlib.Tactic.Linarith

/-!
# Certified finite Bernstein row from enclosed moments

For a prescribed moment approximation and certified error at each index
through N, this module constructs a finite and explicit upper bound for
each actual Bernstein weight and for its quadratic row energy.

For rational approximation/error inputs, the final row upper bound is
a finite rational expression involving only binomial coefficients,
absolute values, finite sums, and squares.

The analytic theorem that the moment errors enclose the ACTUAL xi
moments is NOT derived here. The existing StrongPNTMomentEnclosure
structure keeps that obligation explicit. Neither all-order window
admission nor native RH is asserted without a visible premise.

No local Lean/Lake execution or local kernel audit.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Absolute triangle inequality for a finite real sum, proved without
introducing any new dependency or axiom. -/
private theorem finite_abs_sum_le_sum_abs
    (f : ℕ → ℝ) (s : Finset ℕ) :
    |∑ r ∈ s, f r| ≤ ∑ r ∈ s, |f r| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      calc
        |f k + ∑ r ∈ s, f r| ≤ |f k| + |∑ r ∈ s, f r| :=
          abs_add_le _ _
        _ ≤ |f k| + ∑ r ∈ s, |f r| := add_le_add_right ih _

/-- The Bernstein transform is linear in its ordinary moment input. -/
theorem bernsteinWeight_sub_eq
    (u v : ℕ → ℝ) (N j : ℕ) :
    bernsteinWeight u N j - bernsteinWeight v N j =
      bernsteinWeight (fun k => u k - v k) N j := by
  unfold bernsteinWeight
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- Finite unsigned binomial amplification of the input moment radii. -/
def bernsteinMomentError (e : ℕ → ℝ) (N j : ℕ) : ℝ :=
  (Nat.choose N j : ℝ) *
    ∑ r ∈ Finset.range (N - j + 1),
      (Nat.choose (N - j) r : ℝ) * e (j + r)

/-- A nonnegative error sequence gives nonnegative Bernstein radii. -/
theorem bernsteinMomentError_nonneg
    (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (N j : ℕ) :
    0 ≤ bernsteinMomentError e N j := by
  unfold bernsteinMomentError
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro r hr
  exact mul_nonneg (Nat.cast_nonneg _) (he _)

/-- Absolute difference of two Bernstein weights is bounded by a
finite expression in the momentwise error radii. -/
theorem bernsteinWeight_error_of_prefix
    (u a e : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N)
    (h : ∀ k : ℕ, k ≤ N → |u k - a k| ≤ e k) :
    |bernsteinWeight u N j - bernsteinWeight a N j| ≤
      bernsteinMomentError e N j := by
  rw [bernsteinWeight_sub_eq]
  unfold bernsteinWeight bernsteinMomentError
  have hC : 0 ≤ (Nat.choose N j : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hC]
  apply mul_le_mul_of_nonneg_left ?_ hC
  calc
    |∑ r ∈ Finset.range (N - j + 1),
      (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * (u (j + r) - a (j + r))| ≤
        ∑ r ∈ Finset.range (N - j + 1),
          |(-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * (u (j + r) - a (j + r))| :=
      finite_abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (N - j + 1),
        (Nat.choose (N - j) r : ℝ) * e (j + r) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrlt : r < N - j + 1 := Finset.mem_range.mp hr
      have hindex : j + r ≤ N := by omega
      have hcoeff : 0 ≤ (Nat.choose (N - j) r : ℝ) := Nat.cast_nonneg _
      calc
        |(-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * (u (j + r) - a (j + r))| =
            (Nat.choose (N - j) r : ℝ) * |u (j + r) - a (j + r)| := by
              simp [abs_mul]
        _ ≤ (Nat.choose (N - j) r : ℝ) * e (j + r) :=
          mul_le_mul_of_nonneg_left (h (j + r) hindex) hcoeff

/-- The squared row-energy upper bound determined entirely by the
nominal moment inputs and certified error radii. -/
def finiteRowEnergyUpper (a e : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    (|bernsteinWeight a N j| + bernsteinMomentError e N j) ^ 2

/-- A sound Strong-PNT moment enclosure gives an upper bound for the
unchanged actual Bernstein row energy, not a surrogate sequence. -/
theorem actualBernsteinEnergy_le_finiteRowEnergyUpper
    (D : StrongPNTMomentEnclosure) (N : ℕ) :
    bernsteinEnergy actualNormalizedMoment N ≤
      finiteRowEnergyUpper D.approximation D.error N := by
  unfold bernsteinEnergy finiteRowEnergyUpper
  apply Finset.sum_le_sum
  intro j hj
  have hjN : j ≤ N := by
    have hjlt := Finset.mem_range.mp hj
    omega
  have hdiff := bernsteinWeight_error_of_prefix
    actualNormalizedMoment D.approximation D.error N j hjN
      (fun k hk => D.encloses_actual_moment k)
  change |actualWeight N j - bernsteinWeight D.approximation N j| ≤
    bernsteinMomentError D.error N j at hdiff
  have htriangle : |actualWeight N j| ≤
      |actualWeight N j - bernsteinWeight D.approximation N j| +
        |bernsteinWeight D.approximation N j| := by
    calc
      |actualWeight N j| =
          |(actualWeight N j - bernsteinWeight D.approximation N j) +
            bernsteinWeight D.approximation N j| := by
              rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hbound : |actualWeight N j| ≤
      |bernsteinWeight D.approximation N j| +
        bernsteinMomentError D.error N j := by
    linarith
  have hsq : |actualWeight N j| ^ 2 ≤
      (|bernsteinWeight D.approximation N j| +
        bernsteinMomentError D.error N j) ^ 2 := by
    simpa only [pow_two] using
      (mul_self_le_mul_self (abs_nonneg (actualWeight N j)) hbound)
  simpa only [actualWeight, sq_abs] using hsq

/-- A finite cap-one arithmetic check of the error-enlarged row
certifies the true degree-N moment-energy window. -/
theorem actualMomentEnergyWindow_of_finiteRowUpper
    (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : finiteRowEnergyUpper D.approximation D.error N ≤ 1) :
    ActualMomentEnergyWindow N :=
  (actualMomentEnergyWindow_iff_energy_le_one N).2
    ((actualBernsteinEnergy_le_finiteRowEnergyUpper D N).trans hfit)

/-- An all-order family of finite arithmetic row checks gives literal RH.
The all-order verification premise is explicit and still open. -/
theorem nativeRH_of_all_finiteRowUpper
    (D : StrongPNTMomentEnclosure)
    (hfits : ∀ N : ℕ, 10 ≤ N →
      finiteRowEnergyUpper D.approximation D.error N ≤ 1) :
    _root_.RiemannHypothesis := by
  apply ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH.mp
  intro N hN
  exact actualMomentEnergyWindow_of_finiteRowUpper D N (hfits N hN)

end SmollReemanian
