import SmollReemanian.StrongPNTXiLogDerivative
import W9Certificate.Imported.AnchorHeight
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# W9 zero-free radius-three disk for the regularized zeta-one factor

The earlier Cauchy envelope used only the right-half-plane corridor and
therefore stopped at radius 4/3 around s = 3/2.

A larger disk is available from the exact zero classification already
encoded in the project:
* any zero of riemannZeta₁ away from s=1 gives a zero of riemannZeta;
* a zeta zero that is not a negative even integer is a nontrivial zero;
* W9 forces every nontrivial xi/zeta zero to have |Im s| > 13/2;
* the closed disk |s-3/2| <= 3 has |Im s| <= 3 and Re s >= -3/2,
  so it contains no negative even integer either.

Hence riemannZeta₁ is zero-free on the whole closed radius-three disk.
This gives a much stronger Cauchy contour.  No explicit boundary modulus
constant is constructed and no RH conclusion is claimed.

Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- W9 plus the trivial-zero location excludes every zeta-one zero from the
closed disk centered at 3/2 of radius 3. -/
theorem riemannZetaOne_ne_zero_closedBall_three
    {s : ℂ}
    (hs : s ∈ Metric.closedBall (3 / 2 : ℂ) (3 : ℝ)) :
    riemannZeta₁ s ≠ 0 := by
  intro hzeta1
  have hnorm :
      ‖s - (3 / 2 : ℂ)‖ ≤ (3 : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hreAbs :
      |s.re - (3 / 2 : ℝ)| ≤ (3 : ℝ) := by
    calc
      |s.re - (3 / 2 : ℝ)| =
          |(s - (3 / 2 : ℂ)).re| := by norm_num [Complex.sub_re]
      _ ≤ ‖s - (3 / 2 : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ (3 : ℝ) := hnorm
  have himAbs :
      |s.im| ≤ (3 : ℝ) := by
    calc
      |s.im| = |(s - (3 / 2 : ℂ)).im| := by norm_num [Complex.sub_im]
      _ ≤ ‖s - (3 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ (3 : ℝ) := hnorm
  have hreLower : (-3 / 2 : ℝ) ≤ s.re := by
    have hleft := (abs_le.mp hreAbs).1
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    simpa using hzeta1
  have hzeta : riemannZeta s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1, hzeta1, mul_zero]
  have hnotTrivial :
      ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hreEq : s.re = -2 * ((n : ℝ) + 1) := by
      simpa using congrArg Complex.re hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hnontrivial : AWPIRH.NontrivialZero s :=
    ⟨hzeta, hnotTrivial, hs1⟩
  have hxi : AWPIRH.xi s = 0 :=
    AWPIRH.xi_zero_of_nontrivialZero hnontrivial
  have hheight :=
    AngularMaster.actual_xi_zero_thirteen_halves_lt_abs_im hxi
  linarith

/-- The regularized prime logarithmic derivative is analytic at every point
of the closed radius-three disk. -/
theorem regularizedPrimeLogDerivative_differentiableOn_closedBall_three :
    DifferentiableOn ℂ regularizedPrimeLogDerivative
      (Metric.closedBall (3 / 2 : ℂ) (3 : ℝ)) := by
  intro s hs
  have hzeta1 : riemannZeta₁ s ≠ 0 :=
    riemannZetaOne_ne_zero_closedBall_three hs
  have hzeta1Analytic : AnalyticAt ℂ riemannZeta₁ s := by
    have hglobal : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
    exact hglobal s (by simp)
  have hquot :
      AnalyticAt ℂ
        (fun w : ℂ => deriv riemannZeta₁ w / riemannZeta₁ w) s :=
    hzeta1Analytic.deriv.div hzeta1Analytic hzeta1
  have hreg : AnalyticAt ℂ regularizedPrimeLogDerivative s := by
    unfold regularizedPrimeLogDerivative
    apply AnalyticAt.congr hquot.neg
    filter_upwards with w
    rfl
  exact hreg.differentiableAt.differentiableWithinAt

/-- Numerical boundary input on the stronger radius-three contour. -/
def RegularizedPrimeSphereBoundThree (C : ℝ) : Prop :=
  ∀ s ∈ Metric.sphere (3 / 2 : ℂ) (3 : ℝ),
    ‖regularizedPrimeLogDerivative s‖ ≤ C

/-- The radius-three contour gives exponentially stronger anchor derivative
control than the earlier radius-4/3 envelope. -/
theorem regularizedPrimeLogDerivative_deriv_bound_radiusThree
    (C : ℝ) (hC : RegularizedPrimeSphereBoundThree C) (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
      n.factorial * C / (3 : ℝ) ^ n := by
  have hdiff :
      DiffContOnCl ℂ regularizedPrimeLogDerivative
        (Metric.ball (3 / 2 : ℂ) (3 : ℝ)) :=
    DifferentiableOn.diffContOnCl_ball
      regularizedPrimeLogDerivative_differentiableOn_closedBall_three
      (by exact subset_rfl)
  exact
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      n (by norm_num : (0 : ℝ) < 3) hdiff hC

/-- Compactness of the stronger radius-three boundary guarantees existence
of some finite nonnegative contour bound.  The value is non-effective. -/
theorem exists_regularizedPrimeSphereBoundThree :
    ∃ C : ℝ, 0 ≤ C ∧ RegularizedPrimeSphereBoundThree C := by
  let S : Set ℂ := Metric.sphere (3 / 2 : ℂ) (3 : ℝ)
  have hScompact : IsCompact S := by
    unfold S
    exact isCompact_sphere (3 / 2 : ℂ) (3 : ℝ)
  have hSnonempty : S.Nonempty := by
    unfold S
    exact NormedSpace.sphere_nonempty.mpr
      (by norm_num : (0 : ℝ) ≤ 3)
  have hcont :
      ContinuousOn (fun s : ℂ => ‖regularizedPrimeLogDerivative s‖) S := by
    have hc :
        ContinuousOn regularizedPrimeLogDerivative
          (Metric.closedBall (3 / 2 : ℂ) (3 : ℝ)) :=
      regularizedPrimeLogDerivative_differentiableOn_closedBall_three.continuousOn
    have hsphere :
        S ⊆ Metric.closedBall (3 / 2 : ℂ) (3 : ℝ) := by
      intro s hs
      exact sphere_subset_closedBall (by simpa [S] using hs)
    exact continuous_norm.comp_continuousOn (hc.mono hsphere)
  obtain ⟨x, hxS, hxmax⟩ :=
    hScompact.exists_isMaxOn hSnonempty hcont
  refine ⟨‖regularizedPrimeLogDerivative x‖, norm_nonneg _, ?_⟩
  intro s hs
  exact hxmax (by simpa [S] using hs)


end SmollReemanian
