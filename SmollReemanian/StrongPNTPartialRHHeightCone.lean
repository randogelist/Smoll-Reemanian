import SmollReemanian.StrongPNTHeightConeRate
import SmollReemanian.StrongPNTPartialRHHeightSchedule
import AngularMaster.LowHeightGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial RH through a height produces the moving W9 cone

At a cutoff `H >= 1`, zeros below the cutoff are assumed to lie on the critical
line and hence give real canonical nodes.  Every remaining zero has ordinate
larger than `H`; the critical strip and the existing square-angle lemma place
its normalized inverse-square node in the cone

    (4 * H^2 - 1) * |im q| <= 4 * H * re q.

Together with the moving-cone module this gives spectral rate
`(4 H^2 + 1)/(4 H^2 - 1)`.  The partial-RH premise is intended to be discharged
by a finite zero-isolation and Turing-count packet.  It is not constructed here.

Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open AngularMaster RH_HilbertLimit

/-- Inversion and the positive canonical normalization preserve a homogeneous
right-half-plane cone. -/
theorem canonicalNode_cone_of_actualComplexScale_cone
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (i : ActualPairIndex)
    (hcone : A * |(actualComplexScale i).im| ≤
      B * (actualComplexScale i).re) :
    A * |(canonicalNode i).im| ≤ B * (canonicalNode i).re := by
  have hd : 0 < Complex.normSq (actualComplexScale i) :=
    Complex.normSq_pos.mpr (actualComplexScale_ne_zero i)
  have hinv :
      A * |((actualComplexScale i)⁻¹).im| ≤
        B * ((actualComplexScale i)⁻¹).re := by
    rw [Complex.inv_im, Complex.inv_re, abs_div, abs_neg, abs_of_pos hd]
    have h := mul_le_mul_of_nonneg_right hcone (inv_pos.mpr hd).le
    simpa only [div_eq_mul_inv, mul_assoc] using h
  rw [canonicalNode_eq_inverseScale_mul]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, zero_add, add_zero]
  rw [abs_mul, abs_of_pos (inv_pos.mpr actualKappa_pos)]
  have hscaled :=
    mul_le_mul_of_nonneg_left hinv (inv_pos.mpr actualKappa_pos).le
  nlinarith

/-- Partial RH through `H` gives the corresponding cone for every actual
complex scale. -/
theorem actualComplexScale_heightCone_of_partialRH
    {H : ℝ} (hH : 1 ≤ H) (hpartial : XiZerosCriticalThrough H)
    (i : ActualPairIndex) :
    (4 * H ^ 2 - 1) * |(actualComplexScale i).im| ≤
      4 * H * (actualComplexScale i).re := by
  let w : ℂ := Complex.sqrt (-actualComplexScale i)
  have hsq : w ^ 2 = -actualComplexScale i := by
    exact AWPIRH.complex_sqrt_sq (-actualComplexScale i)
  have hw : w ≠ 0 := by
    intro h
    apply actualComplexScale_ne_zero i
    have hz : -actualComplexScale i = 0 := by
      rw [← hsq, h]
      simp
    simpa using neg_eq_zero.mp hz
  have hxi : AWPIRH.xi ((1 / 2 : ℂ) + w) = 0 := by
    have htheta := actual_theta_neg_complexScale_zero i
    simpa [AWPIRH.theta, AWPIRH.centeredXi, w] using htheta
  by_cases hlow : |((1 / 2 : ℂ) + w).im| ≤ H
  · have hcrit := hpartial ((1 / 2 : ℂ) + w) hxi hlow
    have hwre : w.re = 0 := by
      simp only [Complex.add_re] at hcrit
      norm_num at hcrit
      linarith
    have haim : (actualComplexScale i).im = 0 := by
      have him := congrArg Complex.im hsq
      simp only [pow_two, Complex.mul_im, Complex.neg_im, hwre,
        zero_mul, zero_add] at him
      linarith
    have hare : 0 ≤ (actualComplexScale i).re := by
      have hre := congrArg Complex.re hsq
      simp only [pow_two, Complex.mul_re, Complex.neg_re, hwre,
        zero_mul, zero_sub] at hre
      nlinarith [sq_nonneg w.im]
    rw [haim, abs_zero, mul_zero]
    exact mul_nonneg (by nlinarith) hare
  · have hhigh : H < |w.im| := by
      have : H < |((1 / 2 : ℂ) + w).im| := lt_of_not_ge hlow
      simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using this
    have hstrip := xi_zero_mem_critical_strip hxi
    have hwre : |w.re| < (1 / 2 : ℝ) := by
      apply abs_lt.mpr
      norm_num [Complex.add_re] at hstrip
      constructor <;> linarith
    have hm : 0 < 2 * H := by nlinarith
    have hangle := square_angle_le_cutoff_of_le_abs_im hm hw
      (by nlinarith [mul_pos (by nlinarith : 0 < H) (sub_pos.mpr hwre)] :
        (2 * H) * |w.re| ≤ |w.im|)
    have hangle' :
        -(actualComplexScale i).re / ‖actualComplexScale i‖ ≤
          slopeCutoff (2 * H) := by
      simpa only [hsq, Complex.neg_re, norm_neg] using hangle
    have hn : 0 < ‖actualComplexScale i‖ :=
      norm_pos_iff.mpr (actualComplexScale_ne_zero i)
    have hden : 0 < 1 + (2 * H) ^ 2 := by positivity
    have hmul :
        -(actualComplexScale i).re ≤
          slopeCutoff (2 * H) * ‖actualComplexScale i‖ :=
      (div_le_iff₀ hn).mp hangle'
    have hdiv :
        -(actualComplexScale i).re ≤
          ((1 - (2 * H) ^ 2) * ‖actualComplexScale i‖) /
            (1 + (2 * H) ^ 2) := by
      calc
        -(actualComplexScale i).re ≤
            slopeCutoff (2 * H) * ‖actualComplexScale i‖ := hmul
        _ = ((1 - (2 * H) ^ 2) * ‖actualComplexScale i‖) /
            (1 + (2 * H) ^ 2) := by
          unfold slopeCutoff
          ring
    have hcross := (le_div_iff₀ hden).mp hdiv
    have hlinear :
        (4 * H ^ 2 - 1) * ‖actualComplexScale i‖ ≤
          (4 * H ^ 2 + 1) * (actualComplexScale i).re := by
      nlinarith
    have hA : 0 < 4 * H ^ 2 - 1 := by nlinarith [sq_nonneg H]
    have hrpos : 0 < (actualComplexScale i).re := by
      have hleft : 0 < (4 * H ^ 2 - 1) * ‖actualComplexScale i‖ :=
        mul_pos hA hn
      nlinarith
    have hsqLinear := mul_self_le_mul_self
      (mul_nonneg hA.le hn.le) hlinear
    have hnorm :
        (actualComplexScale i).re ^ 2 +
          (actualComplexScale i).im ^ 2 =
            ‖actualComplexScale i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    by_contra hnot
    have hlt :
        4 * H * (actualComplexScale i).re <
          (4 * H ^ 2 - 1) * |(actualComplexScale i).im| :=
      lt_of_not_ge hnot
    have hsum :
        0 < (4 * H ^ 2 - 1) * |(actualComplexScale i).im| +
          4 * H * (actualComplexScale i).re := by
      nlinarith [abs_nonneg (actualComplexScale i).im]
    have hprod := mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hsqLinear, hnorm, hprod,
      sq_abs (actualComplexScale i).im]

/-- Partial RH through `H` gives the moving canonical height cone. -/
theorem canonicalHeightCone_of_partialRH
    {H : ℝ} (hH : 1 ≤ H) (hpartial : XiZerosCriticalThrough H) :
    CanonicalHeightCone H := by
  intro i
  exact canonicalNode_cone_of_actualComplexScale_cone
    (by nlinarith [sq_nonneg H]) (by nlinarith)
    i (actualComplexScale_heightCone_of_partialRH hH hpartial i)

/-- A partial-RH certificate through a natural height yields the corresponding
spectral rate. -/
theorem spectralRadius_le_one_add_inv_of_partialRH
    (k : ℕ) (hk : 0 < k) (hpartial : XiZerosCriticalThrough k) :
    spectralRadius canonicalNode ≤ 1 + (1 : ℝ) / k := by
  have hkOne : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hk)
  exact (canonicalNode_spectralRadius_le_heightRate hkOne
      (canonicalHeightCone_of_partialRH hkOne hpartial)).trans
    (heightRate_nat_le_one_add_inv k hk)

/-- The all-height finite-zero schedule feeds the moving W9 cone route. -/
theorem nativeRH_of_partialRH_heightRateSchedule
    (h : DiscreteXiZerosCriticalSchedule) :
    _root_.RiemannHypothesis := by
  apply nativeRH_of_discreteCanonicalHeightCones
  intro k hk
  have hkOne : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hk)
  exact canonicalHeightCone_of_partialRH hkOne (h k hk)

end SmollReemanian
