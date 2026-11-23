import SmollReemanian.StrongPNTConePrefix
import RH_HilbertLimit.AnalyticClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global W9 Bernstein-variation envelope

The W9 cone controls both a canonical node and its complementary affine
factor.  Together with exact complex mass one this bounds every canonical
ellipse radius and the total canonical norm mass by `85 / 84`.  The existing
spectral variation theorem then gives the all-degree estimate

    actualVariation N <= (85 / 84) ^ (N + 1).

This is unconditional but exponential with a fixed base greater than one; it
is not by itself a proof of RH.  It supplies the initial quantitative envelope
for cofinal rate-improvement certificates.

Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- The complementary W9 cone gives the same Euclidean comparison for
`1 - canonicalNode i`. -/
theorem canonicalNode_one_sub_norm_le_coneRe
    (i : ActualPairIndex) :
    ‖1 - canonicalNode i‖ ≤
      (85 / 84 : ℝ) * (1 - (canonicalNode i).re) := by
  have hcone := W9Certificate.canonicalNode_complement_cone i
  have hre : 0 ≤ 1 - (canonicalNode i).re := by
    nlinarith [abs_nonneg (canonicalNode i).im]
  have him0 : 0 ≤ 84 * |(canonicalNode i).im| :=
    mul_nonneg (by norm_num) (abs_nonneg _)
  have hre0 : 0 ≤ 13 * (1 - (canonicalNode i).re) :=
    mul_nonneg (by norm_num) hre
  have hconeSq :
      (84 * |(canonicalNode i).im|) ^ 2 ≤
        (13 * (1 - (canonicalNode i).re)) ^ 2 :=
    (sq_le_sq₀ him0 hre0).2 hcone
  have hnorm :
      (1 - (canonicalNode i).re) ^ 2 + (canonicalNode i).im ^ 2 =
        ‖1 - canonicalNode i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_sub]
    ring
  have hscaledSq :
      (84 * ‖1 - canonicalNode i‖) ^ 2 ≤
        (85 * (1 - (canonicalNode i).re)) ^ 2 := by
    nlinarith [hconeSq, hnorm, sq_abs (canonicalNode i).im]
  have hscaled :
      84 * ‖1 - canonicalNode i‖ ≤
        85 * (1 - (canonicalNode i).re) := by
    exact (sq_le_sq₀
      (mul_nonneg (by norm_num) (norm_nonneg _))
      (mul_nonneg (by norm_num) hre)).1 hscaledSq
  nlinarith

/-- Every actual canonical node has W9 ellipse radius at most `85 / 84`. -/
theorem canonicalNode_ellipseRadius_le_w9
    (i : ActualPairIndex) :
    ellipseRadius (canonicalNode i) ≤ (85 / 84 : ℝ) := by
  have hq := canonicalNode_norm_le_coneRe i
  have hc := canonicalNode_one_sub_norm_le_coneRe i
  dsimp [ellipseRadius]
  nlinarith

/-- W9 bounds the full canonical spectral radius. -/
theorem canonicalNode_spectralRadius_le_w9 :
    spectralRadius canonicalNode ≤ (85 / 84 : ℝ) := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro x hx
  rcases hx with rfl | ⟨i, rfl⟩
  · norm_num
  · exact canonicalNode_ellipseRadius_le_w9 i

/-- W9 and real mass one bound the total canonical norm mass. -/
theorem canonicalNode_total_norm_le_w9 :
    (∑' i : ActualPairIndex, ‖canonicalNode i‖) ≤ (85 / 84 : ℝ) := by
  have hscaled : Summable (fun i : ActualPairIndex =>
      (85 / 84 : ℝ) * (canonicalNode i).re) :=
    canonicalNode_re_hasSum_one.summable.mul_left (85 / 84 : ℝ)
  calc
    (∑' i : ActualPairIndex, ‖canonicalNode i‖) ≤
        ∑' i : ActualPairIndex,
          (85 / 84 : ℝ) * (canonicalNode i).re :=
      canonicalNode_norm_summable.tsum_le_tsum
        canonicalNode_norm_le_coneRe hscaled
    _ = (85 / 84 : ℝ) *
        ∑' i : ActualPairIndex, (canonicalNode i).re := by
      rw [tsum_mul_left]
    _ = (85 / 84 : ℝ) := by
      rw [canonicalNode_re_hasSum_one.tsum_eq]
      ring

/-- The unconditional all-degree W9 variation envelope. -/
theorem actualVariation_le_w9_global_rate (N : ℕ) :
    actualVariation N ≤ (85 / 84 : ℝ) ^ (N + 1) := by
  have hbase := actualCanonicalCalibration.variation_upper N
  change actualVariation N ≤
    (∑' i : ActualPairIndex, ‖canonicalNode i‖) *
      spectralRadius canonicalNode ^ N at hbase
  have hOne := one_le_spectralRadius actualCanonicalCalibration.bounded
  change 1 ≤ spectralRadius canonicalNode at hOne
  have hR0 : 0 ≤ spectralRadius canonicalNode := by linarith
  have hpow : spectralRadius canonicalNode ^ N ≤ (85 / 84 : ℝ) ^ N :=
    pow_le_pow_left₀ hR0 canonicalNode_spectralRadius_le_w9 N
  calc
    actualVariation N ≤
        (∑' i : ActualPairIndex, ‖canonicalNode i‖) *
          spectralRadius canonicalNode ^ N := hbase
    _ ≤ (85 / 84 : ℝ) * spectralRadius canonicalNode ^ N :=
      mul_le_mul_of_nonneg_right canonicalNode_total_norm_le_w9
        (pow_nonneg hR0 N)
    _ ≤ (85 / 84 : ℝ) * (85 / 84 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (85 / 84 : ℝ) ^ (N + 1) := by
      rw [pow_succ]
      ring

end SmollReemanian
