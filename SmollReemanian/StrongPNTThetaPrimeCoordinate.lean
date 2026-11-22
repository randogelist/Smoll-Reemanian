import SmollReemanian.StrongPNTXiLogDerivative
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theta-coordinate prime decomposition near the shifted anchor

The already verified xi logarithmic-derivative identity is stated in the
s-variable.  The actual moments, however, use theta(z) = xi(1/2 + sqrt z)
and its logarithmic derivative in the z-variable.

This module records the exact square-root Jacobian.  It does not bound any
Taylor coefficient, prove a strong-PNT remainder estimate, establish a
Bernstein contraction, or prove RH.

Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- The regularized prime logarithmic derivative is analytic at every point
of the W9-certified low-height right-half-plane corridor. -/
theorem regularizedPrimeLogDerivative_analyticAt_corridor
    {s : ℂ} (hre : 0 < s.re)
    (him : |s.im| ≤ (13 / 2 : ℝ)) :
    AnalyticAt ℂ regularizedPrimeLogDerivative s := by
  have hzeta1 : riemannZeta₁ s ≠ 0 :=
    riemannZetaOne_ne_zero_of_re_pos_of_abs_im_le hre him
  have hzeta1Analytic : AnalyticAt ℂ riemannZeta₁ s := by
    have hglobal : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
    exact hglobal s (by simp)
  have hquot :
      AnalyticAt ℂ
        (fun w : ℂ => deriv riemannZeta₁ w / riemannZeta₁ w) s :=
    hzeta1Analytic.deriv.div hzeta1Analytic hzeta1
  unfold regularizedPrimeLogDerivative
  apply AnalyticAt.congr hquot.neg
  filter_upwards with w
  rfl

/-- Exact theta-coordinate version of the prime/archimedean decomposition.
The hypotheses only ensure that the principal complex square root is
differentiable and that the corresponding s-coordinate lies in the
W9 zero-free corridor. -/
theorem actualLogDerivative_eq_primeCoordinate
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hre : 0 < ((1 / 2 : ℂ) + Complex.sqrt z).re)
    (him : |((1 / 2 : ℂ) + Complex.sqrt z).im| ≤ (13 / 2 : ℝ)) :
    actualLogDerivative z =
      (z ^ (-1 / 2 : ℂ) / 2) *
        (1 / ((1 / 2 : ℂ) + Complex.sqrt z) +
          logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + Complex.sqrt z) -
          regularizedPrimeLogDerivative
            ((1 / 2 : ℂ) + Complex.sqrt z)) := by
  let s : ℂ := (1 / 2 : ℂ) + Complex.sqrt z
  have hxi :
      HasDerivAt AWPIRH.xi (deriv AWPIRH.xi s) s :=
    (AWPIRH.xi_differentiable s).hasDerivAt
  have haff :
      HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) + w) 1 (Complex.sqrt z) := by
    simpa using
      ((hasDerivAt_id (Complex.sqrt z)).const_add (1 / 2 : ℂ))
  have hcenter :
      HasDerivAt AWPIRH.centeredXi
        (deriv AWPIRH.xi s) (Complex.sqrt z) := by
    change HasDerivAt
      (fun w : ℂ => AWPIRH.xi ((1 / 2 : ℂ) + w))
      (deriv AWPIRH.xi s) (Complex.sqrt z)
    simpa only [Function.comp_def, mul_one, s] using
      hxi.comp (Complex.sqrt z) haff
  have htheta :
      HasDerivAt AWPIRH.theta
        (deriv AWPIRH.xi s * (z ^ (-1 / 2 : ℂ) / 2)) z := by
    have hcomp := hcenter.comp z (Complex.hasDerivAt_sqrt hz)
    change HasDerivAt
      (fun u : ℂ => AWPIRH.centeredXi (Complex.sqrt u))
      (deriv AWPIRH.xi s * (z ^ (-1 / 2 : ℂ) / 2)) z
    exact hcomp
  have hcorr :
      logDeriv AWPIRH.xi s =
        1 / s + logDeriv Complex.Gammaℝ s -
          regularizedPrimeLogDerivative s :=
    xiLogDerivative_eq_archimedean_sub_regularized hre him
  unfold actualLogDerivative
  rw [htheta.deriv]
  change
    (deriv AWPIRH.xi s * (z ^ (-1 / 2 : ℂ) / 2)) /
        AWPIRH.xi s =
      (z ^ (-1 / 2 : ℂ) / 2) *
        (1 / s + logDeriv Complex.Gammaℝ s -
          regularizedPrimeLogDerivative s)
  calc
    (deriv AWPIRH.xi s * (z ^ (-1 / 2 : ℂ) / 2)) /
        AWPIRH.xi s =
      (z ^ (-1 / 2 : ℂ) / 2) * logDeriv AWPIRH.xi s := by
        rw [logDeriv_apply]
        ring
    _ = _ := by rw [hcorr]

/-- The general theta-coordinate formula agrees at z=1 with the already
verified shifted-anchor decomposition. -/
theorem actualLogDerivative_one_primeCoordinate :
    actualLogDerivative 1 =
      (1 / 2 : ℂ) *
        (1 / (3 / 2 : ℂ) +
          logDeriv Complex.Gammaℝ (3 / 2 : ℂ) -
          regularizedPrimeLogDerivative (3 / 2 : ℂ)) :=
  actualLogDerivative_one_eq_archimedean_sub_regularized

end SmollReemanian
