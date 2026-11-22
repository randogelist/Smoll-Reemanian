import W9Certificate.Arithmetic
import W9Certificate.Imported.AnchorHeight
import AngularMaster.LowHeightGeometry
import RH_HilbertLimit.ZeroBudgetCandidate

/-!
# The W9 finite certificate for the literal actual Bernstein rows

The imported height theorem concerns the same actual `AWPIRH.xi` as HVR.
Its height gap gives the rational cone `84 * |im| <= 13 * re` for every
canonical normalized node. Complex mass one supplies the complementary
cone. The finite checked arithmetic certificate then controls products of
at most ten factors, hence Bernstein rows of degrees zero through nine.

The conclusion is cancellation zero at indices zero through eight only.
No all-order admissibility or Riemann-hypothesis conclusion is asserted.
Prepared by static source inspection; no local Lean or Lake was executed.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate

open AngularMaster RH_HilbertLimit

/-- The imported actual height gap places every theta zero in this sector. -/
theorem theta_zero_sector {z : ℂ} (hz0 : z ≠ 0) (hz : AWPIRH.theta z = 0) :
    z.re / ‖z‖ ≤ -(84 / 85 : ℝ) := by
  let w := Complex.sqrt z
  have hsq : w ^ 2 = z := AWPIRH.complex_sqrt_sq z
  have hw : w ≠ 0 := by
    intro h
    apply hz0
    rw [← hsq, h]
    simp
  have hxi : AWPIRH.xi ((1 / 2 : ℂ) + w) = 0 := hz
  have hstrip := xi_zero_mem_critical_strip hxi
  have hbig := actual_xi_zero_thirteen_halves_lt_abs_im hxi
  have hwre : |w.re| < (1 / 2 : ℝ) := by
    apply abs_lt.mpr
    norm_num [Complex.add_re] at hstrip
    constructor <;> linarith
  have hwim : (13 / 2 : ℝ) < |w.im| := by simpa using hbig
  have hangle := square_angle_le_cutoff_of_le_abs_im
    (by norm_num : (0 : ℝ) < 13) hw
    (by nlinarith : (13 : ℝ) * |w.re| ≤ |w.im|)
  norm_num [hsq, slopeCutoff] at hangle
  exact hangle

/-- The literal complex zero scales satisfy the rational W9 cone. -/
theorem actualComplexScale_cone (i : ActualPairIndex) :
    84 * |(actualComplexScale i).im| ≤ 13 * (actualComplexScale i).re := by
  have hn : 0 < ‖actualComplexScale i‖ :=
    norm_pos_iff.mpr (actualComplexScale_ne_zero i)
  have hangle := theta_zero_sector
    (neg_ne_zero.mpr (actualComplexScale_ne_zero i))
    (actual_theta_neg_complexScale_zero i)
  simp only [Complex.neg_re, norm_neg] at hangle
  have hre : (84 / 85 : ℝ) * ‖actualComplexScale i‖ ≤
      (actualComplexScale i).re := by
    have h := (div_le_iff₀ hn).mp hangle
    linarith
  have hrpos : 0 < (actualComplexScale i).re := by nlinarith
  have hsq := mul_self_le_mul_self
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 84 / 85) hn.le) hre
  have hnorm : (actualComplexScale i).re ^ 2 +
      (actualComplexScale i).im ^ 2 = ‖actualComplexScale i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  by_contra hnot
  have hlt : 13 * (actualComplexScale i).re <
      84 * |(actualComplexScale i).im| := lt_of_not_ge hnot
  have hsum : 0 < 84 * |(actualComplexScale i).im| +
      13 * (actualComplexScale i).re := by
    nlinarith only [hrpos, hlt]
  have hprod := mul_pos (sub_pos.mpr hlt) hsum
  nlinarith only [hsq, hnorm, hprod, sq_abs (actualComplexScale i).im]

/-- Inversion and the positive actual normalization preserve the cone. -/
theorem canonicalNode_cone (i : ActualPairIndex) :
    84 * |(canonicalNode i).im| ≤ 13 * (canonicalNode i).re := by
  have hd : 0 < Complex.normSq (actualComplexScale i) :=
    Complex.normSq_pos.mpr (actualComplexScale_ne_zero i)
  have hinv : 84 * |((actualComplexScale i)⁻¹).im| ≤
      13 * ((actualComplexScale i)⁻¹).re := by
    rw [Complex.inv_im, Complex.inv_re, abs_div, abs_neg, abs_of_pos hd]
    have h := mul_le_mul_of_nonneg_right
      (actualComplexScale_cone i) (inv_pos.mpr hd).le
    simpa only [div_eq_mul_inv, mul_assoc] using h
  rw [canonicalNode_eq_inverseScale_mul]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, zero_add, add_zero]
  rw [abs_mul, abs_of_pos (inv_pos.mpr actualKappa_pos)]
  nlinarith only [mul_le_mul_of_nonneg_left hinv (inv_pos.mpr actualKappa_pos).le]

/-- Complex unit mass transfers the same cone to the complementary node. -/
theorem canonicalNode_complement_cone (i : ActualPairIndex) :
    84 * |(canonicalNode i).im| ≤ 13 * (1 - (canonicalNode i).re) := by
  have hr : HasSum (fun j : ActualPairIndex => (canonicalNode j).re) 1 := by
    simpa using Complex.hasSum_re canonicalNode_mass_one
  have hi : HasSum (fun j : ActualPairIndex => (canonicalNode j).im) 0 := by
    simpa using Complex.hasSum_im canonicalNode_mass_one
  have hp : HasSum
      (fun j : ActualPairIndex =>
        13 * (canonicalNode j).re + 84 * (canonicalNode j).im) (13 : ℝ) := by
    simpa using (hr.mul_left (13 : ℝ)).add (hi.mul_left (84 : ℝ))
  have hm : HasSum
      (fun j : ActualPairIndex =>
        13 * (canonicalNode j).re - 84 * (canonicalNode j).im) (13 : ℝ) := by
    simpa using (hr.mul_left (13 : ℝ)).sub (hi.mul_left (84 : ℝ))
  have hplus := hp.summable.le_tsum i (fun j _ => by
    have h := canonicalNode_cone j
    have hneg := neg_le_abs (canonicalNode j).im
    linarith)
  have hminus := hm.summable.le_tsum i (fun j _ => by
    have h := canonicalNode_cone j
    have hpos := le_abs_self (canonicalNode j).im
    linarith)
  rw [hp.tsum_eq] at hplus
  rw [hm.tsum_eq] at hminus
  have habs : |84 * (canonicalNode i).im| ≤
      13 * (1 - (canonicalNode i).re) := by
    apply abs_le.mpr
    constructor <;> linarith
  calc
    84 * |(canonicalNode i).im| = |84 * (canonicalNode i).im| := by
      rw [abs_mul]
      norm_num
    _ ≤ 13 * (1 - (canonicalNode i).re) := habs

/-- Every actual spectral Bernstein summand has nonnegative real part
through degree nine, using the finite arithmetic certificate. -/
theorem spectralTerm_re_nonneg (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N)
    (i : ActualPairIndex) :
    0 ≤ (spectralTerm N j (canonicalNode i)).re := by
  have hdegree : (j + 1) + (N - j) ≤ 10 := by omega
  have hproduct := re_pow_mul_one_sub_nonneg
    (canonicalNode i) (j + 1) (N - j) hdegree
    (canonicalNode_cone i) (canonicalNode_complement_cone i)
  have hscaled := mul_nonneg (Nat.cast_nonneg (N.choose j) :
      (0 : ℝ) ≤ (N.choose j : ℝ)) hproduct
  simpa [spectralTerm, mul_assoc, Complex.mul_re] using hscaled

/-- Actual canonical power sums transfer the finite cone proof to the
literal actual Bernstein weights. No moment enclosure is assumed. -/
theorem actualWeight_nonneg (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N) :
    0 ≤ actualWeight N j := by
  have hs : HasSum
      (fun i : ActualPairIndex => (spectralTerm N j (canonicalNode i)).re)
      (actualWeight N j) := by
    simpa only [spectralTerm, actualWeight, Complex.ofReal_re] using
      Complex.hasSum_re
        (bernsteinWeight_hasSum actualNormalizedMoment canonicalNode canonicalPowerSums N j)
  rw [← hs.tsum_eq]
  exact tsum_nonneg (fun i => spectralTerm_re_nonneg N j hN hj i)

/-- The actual Bernstein variations are one through degree nine. -/
theorem actualVariation_eq_one (N : ℕ) (hN : N ≤ 9) : actualVariation N = 1 := by
  apply (rowVariation_eq_one_iff actualNormalizedMoment
    actualNormalizedMoment_zero_unconditional N).mpr
  intro j hj
  have hjN : j ≤ N := by
    have h := Finset.mem_range.mp hj
    omega
  exact actualWeight_nonneg N j hN hjN

/-- The certified finite budget range is exactly cancellation indices
zero through eight. This does not assert global zero-budget admissibility. -/
theorem cancellation_eq_zero (n : ℕ) (hn : n < 9) :
    rowCancellation actualNormalizedMoment n = 0 := by
  apply rowCancellation_eq_zero_of_rowVariation_eq
  change actualVariation (n + 1) = actualVariation n
  rw [actualVariation_eq_one (n + 1) (by omega),
    actualVariation_eq_one n (by omega)]

end W9Certificate
