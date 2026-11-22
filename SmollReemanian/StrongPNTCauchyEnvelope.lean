import SmollReemanian.StrongPNTXiLogDerivative
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Effective Cauchy envelope for the regularized prime continuation

W9 keeps the closed disk centered at s=3/2 with radius 4/3 inside a
zero-free corridor for the entire zeta-one factor.  Therefore the
regularized prime logarithmic derivative is differentiable on that
closed disk.

If an external arithmetic argument supplies a numerical bound C on the
boundary sphere, Mathlib's Cauchy estimate yields explicit all-order
derivative bounds at s=3/2.

This module deliberately does not construct such a sphere bound, does not
claim a Taylor remainder small enough for the Bernstein windows, and does
not prove RH.

Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- Analyticity of the regularized prime logarithmic derivative at every
point in the W9-certified low-height right-half-plane corridor. -/
theorem regularizedPrimeLogDerivative_analyticAt_w9Corridor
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

/-- The entire closed Cauchy disk is contained in the W9 corridor. -/
theorem regularizedPrimeLogDerivative_differentiableOn_closedBall_fourThirds :
    DifferentiableOn ℂ regularizedPrimeLogDerivative
      (Metric.closedBall (3 / 2 : ℂ) (4 / 3 : ℝ)) := by
  intro s hs
  have hnorm :
      ‖s - (3 / 2 : ℂ)‖ ≤ (4 / 3 : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hreAbs :
      |s.re - (3 / 2 : ℝ)| ≤ (4 / 3 : ℝ) := by
    calc
      |s.re - (3 / 2 : ℝ)| =
          |(s - (3 / 2 : ℂ)).re| := by norm_num [Complex.sub_re]
      _ ≤ ‖s - (3 / 2 : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ (4 / 3 : ℝ) := hnorm
  have himAbs :
      |s.im| ≤ (4 / 3 : ℝ) := by
    calc
      |s.im| = |(s - (3 / 2 : ℂ)).im| := by norm_num [Complex.sub_im]
      _ ≤ ‖s - (3 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ (4 / 3 : ℝ) := hnorm
  have hre : 0 < s.re := by
    have hleft := (abs_le.mp hreAbs).1
    linarith
  have him : |s.im| ≤ (13 / 2 : ℝ) :=
    himAbs.trans (by norm_num)
  have hanalytic :=
    regularizedPrimeLogDerivative_analyticAt_w9Corridor hre him
  exact hanalytic.differentiableAt.differentiableWithinAt

/-- Numerical boundary input still missing from the arithmetic side. -/
def RegularizedPrimeSphereBound (C : ℝ) : Prop :=
  ∀ s ∈ Metric.sphere (3 / 2 : ℂ) (4 / 3 : ℝ),
    ‖regularizedPrimeLogDerivative s‖ ≤ C

/-- An explicit boundary norm bound gives an explicit all-orders Cauchy
estimate at the prime anchor. -/
theorem regularizedPrimeLogDerivative_deriv_bound_of_sphereBound
    (C : ℝ) (hC : RegularizedPrimeSphereBound C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
      n.factorial * C / (4 / 3 : ℝ) ^ n := by
  have hdiffClosed :=
    regularizedPrimeLogDerivative_differentiableOn_closedBall_fourThirds
  have hdiff :
      DiffContOnCl ℂ regularizedPrimeLogDerivative
        (Metric.ball (3 / 2 : ℂ) (4 / 3 : ℝ)) :=
    DifferentiableOn.diffContOnCl_ball hdiffClosed (by exact subset_rfl)
  exact
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      n (by norm_num : (0 : ℝ) < 4 / 3) hdiff hC

/-- Compactness of the certified boundary sphere guarantees existence of
some finite nonnegative sphere bound.  This theorem is intentionally
non-effective: it does not compute or finitely certify the constant. -/
theorem exists_regularizedPrimeSphereBound :
    ∃ C : ℝ, 0 ≤ C ∧ RegularizedPrimeSphereBound C := by
  let S : Set ℂ := Metric.sphere (3 / 2 : ℂ) (4 / 3 : ℝ)
  have hScompact : IsCompact S := by
    simpa [S] using
      (Metric.isCompact_sphere (3 / 2 : ℂ) (4 / 3 : ℝ))
  have hSnonempty : S.Nonempty := by
    simpa [S] using
      (NormedSpace.sphere_nonempty.mpr
        (by norm_num : (0 : ℝ) ≤ 4 / 3))
  have hcont :
      ContinuousOn (fun s : ℂ => ‖regularizedPrimeLogDerivative s‖) S := by
    have hd :=
      regularizedPrimeLogDerivative_differentiableOn_closedBall_fourThirds
    have hc :
        ContinuousOn regularizedPrimeLogDerivative
          (Metric.closedBall (3 / 2 : ℂ) (4 / 3 : ℝ)) :=
      hd.continuousOn
    have hsphere :
        S ⊆ Metric.closedBall (3 / 2 : ℂ) (4 / 3 : ℝ) := by
      intro s hs
      exact Metric.sphere_subset_closedBall (by simpa [S] using hs)
    exact continuous_norm.comp_continuousOn (hc.mono hsphere)
  obtain ⟨x, hxS, hxmax⟩ :=
    hScompact.exists_isMaxOn hSnonempty hcont
  refine ⟨‖regularizedPrimeLogDerivative x‖, norm_nonneg _, ?_⟩
  intro s hs
  exact hxmax (by simpa [S] using hs)


end SmollReemanian
