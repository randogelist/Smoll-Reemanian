import SmollReemanian.StrongPNTXiLogDerivative
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Taylor transport of the regularized prime logarithmic derivative

W9 excludes zeros of the entire zeta-one factor throughout a low-height
right-half-plane corridor.  The disk centered at s=3/2 with radius 5/4
lies inside that corridor and contains the critical-center point s=1/2.

Therefore every derivative of the regularized prime logarithmic derivative
at s=1/2 is the exact Taylor sum of derivatives at s=3/2.

This is an exact analytic continuation statement.  It supplies no effective
finite truncation bound, no Bernstein-window contraction, and no RH proof.
Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace SmollReemanian

/-- Local self-contained corridor analyticity for the regularized prime object. -/
theorem regularizedPrimeLogDerivative_analyticAt_centerCorridor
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

/-- The radius-5/4 disk around 3/2 is contained in the W9-certified corridor,
hence the regularized prime logarithmic derivative is analytic there. -/
theorem regularizedPrimeLogDerivative_analyticOnNhd_ball_threeHalves :
    AnalyticOnNhd ℂ regularizedPrimeLogDerivative
      (Metric.ball (3 / 2 : ℂ) (5 / 4 : ℝ)) := by
  intro s hs
  have hnorm :
      ‖s - (3 / 2 : ℂ)‖ < (5 / 4 : ℝ) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hs
  have hreAbs :
      |s.re - (3 / 2 : ℝ)| < (5 / 4 : ℝ) := by
    calc
      |s.re - (3 / 2 : ℝ)| =
          |(s - (3 / 2 : ℂ)).re| := by norm_num [Complex.sub_re]
      _ ≤ ‖s - (3 / 2 : ℂ)‖ := Complex.abs_re_le_norm _
      _ < (5 / 4 : ℝ) := hnorm
  have himAbs :
      |s.im| < (5 / 4 : ℝ) := by
    calc
      |s.im| = |(s - (3 / 2 : ℂ)).im| := by norm_num [Complex.sub_im]
      _ ≤ ‖s - (3 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
      _ < (5 / 4 : ℝ) := hnorm
  have hre : 0 < s.re := by
    have hleft := (abs_lt.mp hreAbs).1
    linarith
  have him : |s.im| ≤ (13 / 2 : ℝ) := by
    exact le_of_lt (himAbs.trans (by norm_num))
  exact regularizedPrimeLogDerivative_analyticAt_centerCorridor hre him

/-- All iterated derivatives remain differentiable throughout the transport
disk. -/
theorem regularizedPrimeLogDerivative_iteratedDeriv_differentiableOn_ball
    (n : ℕ) :
    DifferentiableOn ℂ
      (iteratedDeriv n regularizedPrimeLogDerivative)
      (Metric.ball (3 / 2 : ℂ) (5 / 4 : ℝ)) := by
  have h :=
    regularizedPrimeLogDerivative_analyticOnNhd_ball_threeHalves
  simpa only [iteratedDeriv_eq_iterate] using
    (h.iterated_deriv n).differentiableOn

/-- Exact Taylor transport, retaining Mathlib's native scalar-action form. -/
theorem regularizedPrimeLogDerivative_centerTaylor_hasSum_raw
    (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ •
          ((1 / 2 : ℂ) - (3 / 2 : ℂ)) ^ m •
          iteratedDeriv m
            (iteratedDeriv n regularizedPrimeLogDerivative)
            (3 / 2 : ℂ))
      (iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)) := by
  have hpoint :
      (1 / 2 : ℂ) ∈
        Metric.ball (3 / 2 : ℂ) (5 / 4 : ℝ) := by
    norm_num [Metric.mem_ball, dist_eq_norm]
  exact Complex.hasSum_taylorSeries_on_ball
    (regularizedPrimeLogDerivative_iteratedDeriv_differentiableOn_ball n)
    hpoint

/-- Iterated differentiation orders add for the regularized prime object. -/
theorem iteratedDeriv_iteratedDeriv_regularizedPrimeLogDerivative
    (m n : ℕ) (s : ℂ) :
    iteratedDeriv m
        (iteratedDeriv n regularizedPrimeLogDerivative) s =
      iteratedDeriv (m + n) regularizedPrimeLogDerivative s := by
  simp only [iteratedDeriv_eq_iterate]
  exact congrFun
    (Function.iterate_add_apply
      (deriv : (ℂ → ℂ) → (ℂ → ℂ))
      m n regularizedPrimeLogDerivative).symm s

/-- Exact all-orders transport from the prime anchor s=3/2 to s=1/2. -/
theorem regularizedPrimeLogDerivative_centerTaylor_hasSum
    (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n)
              regularizedPrimeLogDerivative (3 / 2 : ℂ)))
      (iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)) := by
  have h := regularizedPrimeLogDerivative_centerTaylor_hasSum_raw n
  rw [show (1 / 2 : ℂ) - (3 / 2 : ℂ) = -1 by norm_num] at h
  simpa only [smul_eq_mul,
    iteratedDeriv_iteratedDeriv_regularizedPrimeLogDerivative] using h

end SmollReemanian
