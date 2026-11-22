import SmollReemanian.StrongPNTZetaOneContinuation
import SmollReemanian.StrongPNTXiZetaOneFactor
import SmollReemanian.StrongPNTShiftedAnchor
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact xi logarithmic derivative through the pole-free prime continuation

On the W9 low-height right-half-plane corridor,
  xi(s) = (s/2) * Gamma_R(s) * zeta1(s)
with all three factors nonzero.  Differentiating the local identity gives
  logDeriv xi = 1/s + logDeriv Gamma_R - regularizedPrimeLogDerivative.

The final theorem specializes this to s=3/2 and the literal theta
logarithmic derivative at z=1.  This is still only an exact bridge:
no quantitative Taylor remainder, Bernstein contraction, or RH proof
is asserted.

Only authorized source-matched external CI may compile and audit.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- Gamma_R is differentiable throughout the open right half-plane.
We recover it by inverting Mathlib's globally differentiable reciprocal. -/
theorem gammaR_differentiableAt_of_re_pos
    {s : ℂ} (hre : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hGamma : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hinv :
      DifferentiableAt ℂ (fun z : ℂ => (Complex.Gammaℝ z)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv s
  have hinvinv :
      DifferentiableAt ℂ
        (fun z : ℂ => ((Complex.Gammaℝ z)⁻¹)⁻¹) s :=
    hinv.inv (inv_ne_zero hGamma)
  simpa only [inv_inv] using hinvinv

/-- The pole-free xi factorization holds as a germ at every point of the
open right half-plane. -/
theorem xi_eq_zetaOne_factor_eventually
    {s : ℂ} (hre : 0 < s.re) :
    AWPIRH.xi =ᶠ[𝓝 s]
      (fun z : ℂ => (z / 2) * Complex.Gammaℝ z * riemannZeta₁ z) := by
  have hU : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
  filter_upwards [hU] with z hz
  exact xi_eq_s_div_two_mul_gammaR_mul_zetaOne_of_re_pos hz

/-- Exact corridor identity joining the literal actual xi to the
regularized prime logarithmic derivative. -/
theorem xiLogDerivative_eq_archimedean_sub_regularized
    {s : ℂ} (hre : 0 < s.re)
    (him : |s.im| ≤ (13 / 2 : ℝ)) :
    logDeriv AWPIRH.xi s =
      1 / s + logDeriv Complex.Gammaℝ s -
        regularizedPrimeLogDerivative s := by
  have hs0 : s ≠ 0 := by
    intro hs
    subst s
    norm_num at hre
  have hGamma : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hzeta1 : riemannZeta₁ s ≠ 0 :=
    riemannZetaOne_ne_zero_of_re_pos_of_abs_im_le hre him
  have hGammaDiff : DifferentiableAt ℂ Complex.Gammaℝ s :=
    gammaR_differentiableAt_of_re_pos hre
  have hzeta1Diff : DifferentiableAt ℂ riemannZeta₁ s :=
    differentiable_riemannZeta₁ s
  have hlin : DifferentiableAt ℂ (fun z : ℂ => z / 2) s :=
    differentiableAt_id.div_const (2 : ℂ)
  have hprod :
      DifferentiableAt ℂ
        (fun z : ℂ => (z / 2) * Complex.Gammaℝ z) s :=
    hlin.mul hGammaDiff
  have hderiv :
      deriv AWPIRH.xi s =
        deriv (fun z : ℂ =>
          (z / 2) * Complex.Gammaℝ z * riemannZeta₁ z) s :=
    Filter.EventuallyEq.deriv_eq
      (xi_eq_zetaOne_factor_eventually hre)
  rw [logDeriv_apply, hderiv,
    xi_eq_s_div_two_mul_gammaR_mul_zetaOne_of_re_pos hre]
  unfold regularizedPrimeLogDerivative
  rw [logDeriv_apply, logDeriv_apply,
    deriv_fun_mul hprod hzeta1Diff,
    deriv_fun_mul hlin hGammaDiff,
    deriv_div_const, deriv_id'']
  field_simp [hs0, hGamma, hzeta1] <;> ring

/-- Exact prime/archimedean decomposition of the literal theta logarithmic
derivative at the shifted point z=1 (s=3/2). -/
theorem actualLogDerivative_one_eq_archimedean_sub_regularized :
    actualLogDerivative 1 =
      (1 / 2 : ℂ) *
        (1 / (3 / 2 : ℂ) +
          logDeriv Complex.Gammaℝ (3 / 2 : ℂ) -
          regularizedPrimeLogDerivative (3 / 2 : ℂ)) := by
  have hcorr :=
    xiLogDerivative_eq_archimedean_sub_regularized
      (s := (3 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hxi : AWPIRH.xi (3 / 2 : ℂ) ≠ 0 :=
    AWPIRH.xi_ne_zero_of_one_le_re (by norm_num)
  rw [actualLogDerivative_one_eq_xiLogDerivative]
  calc
    deriv AWPIRH.xi (3 / 2 : ℂ) /
        (2 * AWPIRH.xi (3 / 2 : ℂ)) =
      (1 / 2 : ℂ) * logDeriv AWPIRH.xi (3 / 2 : ℂ) := by
        rw [logDeriv_apply]
        field_simp [hxi] <;> ring
    _ = _ := by rw [hcorr]

end SmollReemanian
