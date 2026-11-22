import SmollReemanian.StrongPNTCauchyEnvelope
import Mathlib.Tactic.NormNum

/-!
# Effective Taylor coefficient majorants from a Cauchy sphere bound

Given an explicit numerical bound on the regularized prime logarithmic
derivative on the W9-certified sphere of radius 4/3 around s=3/2,
the already verified Cauchy estimate controls every Taylor coefficient.

This file only builds the coefficient majorant.  Identification of the
infinite Taylor sum with the center value is kept in the separate exact
center-transport branch.  A finite remainder theorem will combine the two
after both interfaces are externally verified.

No sphere bound, Bernstein contraction, or RH proof is asserted.
Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- The m-th Taylor term contributing to the n-th center derivative. -/
def regularizedPrimeCenterTaylorTerm (n m : ℕ) : ℂ :=
  (m.factorial : ℂ)⁻¹ *
    ((-1 : ℂ) ^ m *
      iteratedDeriv (m + n) regularizedPrimeLogDerivative (3 / 2 : ℂ))

/-- Cauchy-majorant for the norm of the corresponding Taylor term. -/
def regularizedPrimeTaylorMajorant (C : ℝ) (n m : ℕ) : ℝ :=
  (m.factorial : ℝ)⁻¹ *
    (((m + n).factorial : ℝ) * C /
      (4 / 3 : ℝ) ^ (m + n))

/-- An explicit sphere bound controls every shifted Taylor coefficient. -/
theorem regularizedPrimeCenterTaylorTerm_norm_le_majorant
    (C : ℝ) (hC : RegularizedPrimeSphereBound C)
    (n m : ℕ) :
    ‖regularizedPrimeCenterTaylorTerm n m‖ ≤
      regularizedPrimeTaylorMajorant C n m := by
  have hD :=
    regularizedPrimeLogDerivative_deriv_bound_of_sphereBound
      C hC (m + n)
  unfold regularizedPrimeCenterTaylorTerm regularizedPrimeTaylorMajorant
  simp only [norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, mul_one]
  exact
    mul_le_mul_of_nonneg_left hD
      (inv_nonneg.mpr (Nat.cast_nonneg m.factorial))

/-- The sphere-bound constant is automatically nonnegative. -/
theorem regularizedPrimeSphereBound_nonneg
    (C : ℝ) (hC : RegularizedPrimeSphereBound C) :
    0 ≤ C := by
  let s : ℂ := (3 / 2 : ℂ) + (4 / 3 : ℝ)
  have hs :
      s ∈ Metric.sphere (3 / 2 : ℂ) (4 / 3 : ℝ) := by
    simp [s, Metric.mem_sphere, dist_eq_norm]
    norm_num
  exact (norm_nonneg (regularizedPrimeLogDerivative s)).trans (hC s hs)

end SmollReemanian
