import SmollReemanian.StrongPNTConePrefix
import SmollReemanian.StrongPNTRationalDiscreteSchedule
import RH_HilbertLimit.AnalyticClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving-height canonical cone rates

For `H >= 1`, the cone

    (4 * H^2 - 1) * |im q| <= 4 * H * re q

has Euclidean factor

    (4 * H^2 + 1) / (4 * H^2 - 1).

Exact complex mass one transfers the cone from each canonical node to its
complement.  Hence a uniform cone at height `H` bounds the full canonical
spectral radius by the displayed factor.  At a positive natural height `k`
this factor is at most `1 + 1/k`.

The source of the moving cone is deliberately separate.  A later finite-height
zero-isolation and Turing-count adapter may prove it from partial RH through
height `H`.  This file does not construct that adapter or any all-height
certificate schedule.

Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter

namespace SmollReemanian

open RH_HilbertLimit

/-- The uniform canonical cone associated with a zero-height cutoff `H`. -/
def CanonicalHeightCone (H : ℝ) : Prop :=
  ∀ i : ActualPairIndex,
    (4 * H ^ 2 - 1) * |(canonicalNode i).im| ≤
      4 * H * (canonicalNode i).re

/-- Complex mass one transfers any moving-height cone to the complementary
canonical node. -/
theorem canonicalNode_complement_heightCone
    {H : ℝ} (hH : 1 ≤ H) (hcone : CanonicalHeightCone H)
    (i : ActualPairIndex) :
    (4 * H ^ 2 - 1) * |(canonicalNode i).im| ≤
      4 * H * (1 - (canonicalNode i).re) := by
  have hA : 0 ≤ 4 * H ^ 2 - 1 := by nlinarith [sq_nonneg H]
  have hr : HasSum (fun j : ActualPairIndex => (canonicalNode j).re) 1 := by
    simpa using Complex.hasSum_re canonicalNode_mass_one
  have hi : HasSum (fun j : ActualPairIndex => (canonicalNode j).im) 0 := by
    simpa using Complex.hasSum_im canonicalNode_mass_one
  have hp : HasSum
      (fun j : ActualPairIndex =>
        4 * H * (canonicalNode j).re +
          (4 * H ^ 2 - 1) * (canonicalNode j).im)
      (4 * H) := by
    simpa using
      (hr.mul_left (4 * H)).add (hi.mul_left (4 * H ^ 2 - 1))
  have hm : HasSum
      (fun j : ActualPairIndex =>
        4 * H * (canonicalNode j).re -
          (4 * H ^ 2 - 1) * (canonicalNode j).im)
      (4 * H) := by
    simpa using
      (hr.mul_left (4 * H)).sub (hi.mul_left (4 * H ^ 2 - 1))
  have hplus := hp.summable.le_tsum i (fun j _ => by
    have hj := hcone j
    have him := neg_le_abs (canonicalNode j).im
    have hscaled := mul_le_mul_of_nonneg_left him hA
    nlinarith)
  have hminus := hm.summable.le_tsum i (fun j _ => by
    have hj := hcone j
    have him := le_abs_self (canonicalNode j).im
    have hscaled := mul_le_mul_of_nonneg_left him hA
    nlinarith)
  rw [hp.tsum_eq] at hplus
  rw [hm.tsum_eq] at hminus
  have habs :
      |(4 * H ^ 2 - 1) * (canonicalNode i).im| ≤
        4 * H * (1 - (canonicalNode i).re) := by
    apply abs_le.mpr
    constructor <;> nlinarith
  calc
    (4 * H ^ 2 - 1) * |(canonicalNode i).im| =
        |(4 * H ^ 2 - 1) * (canonicalNode i).im| := by
      rw [abs_mul, abs_of_nonneg hA]
    _ ≤ 4 * H * (1 - (canonicalNode i).re) := habs

/-- One moving-height cone gives the exact Euclidean norm comparison. -/
theorem norm_le_heightRate_of_cone
    {H : ℝ} (hH : 1 ≤ H) {z : ℂ}
    (hcone : (4 * H ^ 2 - 1) * |z.im| ≤ 4 * H * z.re) :
    ‖z‖ ≤ ((4 * H ^ 2 + 1) / (4 * H ^ 2 - 1)) * z.re := by
  have hA : 0 < 4 * H ^ 2 - 1 := by nlinarith [sq_nonneg H]
  have hB : 0 < 4 * H := by nlinarith
  have hleft : 0 ≤ (4 * H ^ 2 - 1) * |z.im| :=
    mul_nonneg hA.le (abs_nonneg _)
  have hre : 0 ≤ z.re := by
    have hright : 0 ≤ 4 * H * z.re := hleft.trans hcone
    nlinarith
  have hconeSq :
      ((4 * H ^ 2 - 1) * |z.im|) ^ 2 ≤
        (4 * H * z.re) ^ 2 :=
    (sq_le_sq₀ hleft (mul_nonneg hB.le hre)).2 hcone
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hscaledSq :
      ((4 * H ^ 2 - 1) * ‖z‖) ^ 2 ≤
        ((4 * H ^ 2 + 1) * z.re) ^ 2 := by
    nlinarith [hconeSq, hnorm, sq_abs z.im]
  have hscaled :
      (4 * H ^ 2 - 1) * ‖z‖ ≤
        (4 * H ^ 2 + 1) * z.re := by
    exact (sq_le_sq₀
      (mul_nonneg hA.le (norm_nonneg _))
      (mul_nonneg (by nlinarith : 0 ≤ 4 * H ^ 2 + 1) hre)).1 hscaledSq
  calc
    ‖z‖ ≤ ((4 * H ^ 2 + 1) * z.re) / (4 * H ^ 2 - 1) := by
      apply (le_div_iff₀ hA).2
      simpa only [mul_comm] using hscaled
    _ = ((4 * H ^ 2 + 1) / (4 * H ^ 2 - 1)) * z.re := by ring

/-- Every canonical node in the moving cone has the corresponding ellipse
radius bound. -/
theorem canonicalNode_ellipseRadius_le_heightRate
    {H : ℝ} (hH : 1 ≤ H) (hcone : CanonicalHeightCone H)
    (i : ActualPairIndex) :
    ellipseRadius (canonicalNode i) ≤
      (4 * H ^ 2 + 1) / (4 * H ^ 2 - 1) := by
  have hq := norm_le_heightRate_of_cone hH (hcone i)
  have hcCone := canonicalNode_complement_heightCone hH hcone i
  have hcRaw :
      (4 * H ^ 2 - 1) * |(1 - canonicalNode i).im| ≤
        4 * H * (1 - canonicalNode i).re := by
    simpa [Complex.sub_im, Complex.sub_re, abs_neg] using hcCone
  have hc := norm_le_heightRate_of_cone hH hcRaw
  dsimp [ellipseRadius]
  nlinarith

/-- A uniform moving-height cone bounds the full actual canonical radius. -/
theorem canonicalNode_spectralRadius_le_heightRate
    {H : ℝ} (hH : 1 ≤ H) (hcone : CanonicalHeightCone H) :
    spectralRadius canonicalNode ≤
      (4 * H ^ 2 + 1) / (4 * H ^ 2 - 1) := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro x hx
  rcases hx with rfl | ⟨i, rfl⟩
  · have hden : 0 < 4 * H ^ 2 - 1 := by nlinarith [sq_nonneg H]
    apply (le_div_iff₀ hden).2
    nlinarith
  · exact canonicalNode_ellipseRadius_le_heightRate hH hcone i

/-- Any height whose squared angular budget dominates `2k` gives rate
`1 + 1/k`. -/
theorem heightRate_le_one_add_inv_of_budget
    {H : ℝ} (hH : 1 ≤ H) (k : ℕ) (hk : 0 < k)
    (hbudget : (2 : ℝ) * k ≤ 4 * H ^ 2 - 1) :
    (4 * H ^ 2 + 1) / (4 * H ^ 2 - 1) ≤
      1 + (1 : ℝ) / k := by
  have hA : 0 < 4 * H ^ 2 - 1 := by nlinarith [sq_nonneg H]
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio :
      (4 * H ^ 2 + 1) / (4 * H ^ 2 - 1) =
        1 + 2 / (4 * H ^ 2 - 1) := by
    field_simp [ne_of_gt hA]
    <;> ring
  rw [hratio]
  apply add_le_add_left
  exact (div_le_div_iff₀ hA hkR).2 (by simpa only [one_mul] using hbudget)

/-- At a positive natural height, the moving W9 rate is at most `1 + 1/k`. -/
theorem heightRate_nat_le_one_add_inv
    (k : ℕ) (hk : 0 < k) :
    (4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1) ≤
      1 + (1 : ℝ) / k := by
  have hkOne : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hk)
  apply heightRate_le_one_add_inv_of_budget hkOne k hk
  nlinarith [sq_nonneg ((k : ℝ) - 1)]

/-- A moving cone at every positive integer height forces radius one and closes
literal native RH. -/
def DiscreteCanonicalHeightCones : Prop :=
  ∀ k : ℕ, 0 < k → CanonicalHeightCone k

theorem nativeRH_of_discreteCanonicalHeightCones
    (h : DiscreteCanonicalHeightCones) :
    _root_.RiemannHypothesis := by
  have hRone : spectralRadius canonicalNode = 1 := by
    apply le_antisymm
    · by_contra hnot
      have hRgt : 1 < spectralRadius canonicalNode :=
        lt_of_not_ge hnot
      obtain ⟨k, hkpos, _hk0, hsmall⟩ :=
        exists_discrete_precision_index 0
          ((spectralRadius canonicalNode - 1) / 2) (by linarith)
      have hcone := h k hkpos
      have hkOne : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hbound := canonicalNode_spectralRadius_le_heightRate hkOne hcone
      have hrate := heightRate_nat_le_one_add_inv k hkpos
      have hle : spectralRadius canonicalNode ≤
          1 + (1 : ℝ) / k := hbound.trans hrate
      linarith
    · exact one_le_spectralRadius actualCanonicalCalibration.bounded
  exact actualCanonicalCalibration.radius_one_iff_nativeRH.mp hRone

end SmollReemanian
