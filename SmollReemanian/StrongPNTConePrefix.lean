import SmollReemanian.StrongPNTSpectralEnclosure
import W9Certificate.Actual
import Mathlib.Tactic.Nlinarith

/-!
# Automatic spectral tail bounds from the W9 cone

The finite W9 geometry places every canonical normalized zero node in the
right-half-plane cone

    84 * |im q| ≤ 13 * re q.

Since the canonical nodes have total complex mass one, the real mass omitted
by any finite node set controls both the norm of each omitted node and the
total omitted norm.  Thus a finite spectral set determines its own geometric
Strong-PNT enclosure; separate radius and mass inputs are unnecessary.

The remaining computational task is to construct and certify a useful finite
set of actual canonical nodes.  No local Lean or Lake execution was performed.
External CI is the compiler and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- W9's canonical cone puts every node in the closed right half-plane. -/
theorem canonicalNode_re_nonneg_of_w9 (i : ActualPairIndex) :
    0 ≤ (canonicalNode i).re := by
  have hcone := W9Certificate.canonicalNode_cone i
  nlinarith [abs_nonneg (canonicalNode i).im]

/-- Exact real mass one for the canonical node family. -/
theorem canonicalNode_re_hasSum_one :
    HasSum (fun i : ActualPairIndex => (canonicalNode i).re) 1 := by
  simpa using Complex.hasSum_re canonicalNode_mass_one

/-- The rational W9 cone gives the exact Euclidean comparison
`84 * ‖q‖ ≤ 85 * re q`. -/
theorem canonicalNode_norm_le_coneRe (i : ActualPairIndex) :
    ‖canonicalNode i‖ ≤ (85 / 84 : ℝ) * (canonicalNode i).re := by
  have hcone := W9Certificate.canonicalNode_cone i
  have hre : 0 ≤ (canonicalNode i).re := canonicalNode_re_nonneg_of_w9 i
  have him0 : 0 ≤ 84 * |(canonicalNode i).im| :=
    mul_nonneg (by norm_num) (abs_nonneg _)
  have hre0 : 0 ≤ 13 * (canonicalNode i).re :=
    mul_nonneg (by norm_num) hre
  have hconeSq :
      (84 * |(canonicalNode i).im|) ^ 2 ≤
        (13 * (canonicalNode i).re) ^ 2 :=
    (sq_le_sq₀ him0 hre0).2 hcone
  have hnorm :
      (canonicalNode i).re ^ 2 + (canonicalNode i).im ^ 2 =
        ‖canonicalNode i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hscaledSq :
      (84 * ‖canonicalNode i‖) ^ 2 ≤
        (85 * (canonicalNode i).re) ^ 2 := by
    nlinarith [hconeSq, hnorm, sq_abs (canonicalNode i).im]
  have hscaled :
      84 * ‖canonicalNode i‖ ≤ 85 * (canonicalNode i).re := by
    exact (sq_le_sq₀
      (mul_nonneg (by norm_num) (norm_nonneg _))
      (mul_nonneg (by norm_num) hre)).1 hscaledSq
  nlinarith

/-- Real canonical mass omitted by a finite spectral set. -/
def coneResidualReal (s : Finset ActualPairIndex) : ℝ :=
  1 - ∑ i ∈ s, (canonicalNode i).re

/-- Norm budget forced by the W9 cone from the omitted real mass. -/
def coneResidualBound (s : Finset ActualPairIndex) : ℝ :=
  (85 / 84 : ℝ) * coneResidualReal s

/-- Every finite partial real mass is at most one. -/
theorem finite_re_sum_le_one (s : Finset ActualPairIndex) :
    (∑ i ∈ s, (canonicalNode i).re) ≤ 1 := by
  have h := canonicalNode_re_hasSum_one.summable.sum_le_tsum s
    (fun i _ => canonicalNode_re_nonneg_of_w9 i)
  simpa only [canonicalNode_re_hasSum_one.tsum_eq] using h

/-- The residual real mass is nonnegative. -/
theorem coneResidualReal_nonneg (s : Finset ActualPairIndex) :
    0 ≤ coneResidualReal s := by
  exact sub_nonneg.mpr (finite_re_sum_le_one s)

/-- The induced norm budget is nonnegative. -/
theorem coneResidualBound_nonneg (s : Finset ActualPairIndex) :
    0 ≤ coneResidualBound s := by
  exact mul_nonneg (by norm_num) (coneResidualReal_nonneg s)

/-- The real mass of the complement is exactly the finite-set residual. -/
theorem outside_re_tsum_eq_residual (s : Finset ActualPairIndex) :
    (∑' i : SpectralOutside s, (canonicalNode i.1).re) =
      coneResidualReal s := by
  have hsplit := canonicalNode_re_hasSum_one.summable.sum_add_tsum_compl (s := s)
  rw [canonicalNode_re_hasSum_one.tsum_eq] at hsplit
  unfold coneResidualReal
  linarith

/-- One omitted real coordinate cannot exceed all omitted real mass. -/
theorem outside_re_le_residual
    (s : Finset ActualPairIndex) (i : SpectralOutside s) :
    (canonicalNode i.1).re ≤ coneResidualReal s := by
  have hsummable : Summable (fun j : SpectralOutside s =>
      (canonicalNode j.1).re) :=
    canonicalNode_re_hasSum_one.summable.subtype _
  have h := hsummable.le_tsum i
    (fun j _ => canonicalNode_re_nonneg_of_w9 j.1)
  rw [outside_re_tsum_eq_residual s] at h
  exact h

/-- Every omitted node is bounded by the same residual cone budget. -/
theorem outside_norm_le_coneResidualBound
    (s : Finset ActualPairIndex) (i : SpectralOutside s) :
    ‖canonicalNode i.1‖ ≤ coneResidualBound s := by
  calc
    ‖canonicalNode i.1‖ ≤
        (85 / 84 : ℝ) * (canonicalNode i.1).re :=
      canonicalNode_norm_le_coneRe i.1
    _ ≤ (85 / 84 : ℝ) * coneResidualReal s :=
      mul_le_mul_of_nonneg_left (outside_re_le_residual s i) (by norm_num)
    _ = coneResidualBound s := rfl

/-- The total omitted norm is bounded by the same residual cone budget. -/
theorem outside_norm_tsum_le_coneResidualBound
    (s : Finset ActualPairIndex) :
    (∑' i : SpectralOutside s, ‖canonicalNode i.1‖) ≤
      coneResidualBound s := by
  have hnorm : Summable (fun i : SpectralOutside s =>
      ‖canonicalNode i.1‖) :=
    canonicalNode_norm_summable.subtype _
  have hre : Summable (fun i : SpectralOutside s =>
      (canonicalNode i.1).re) :=
    canonicalNode_re_hasSum_one.summable.subtype _
  have hscaled : Summable (fun i : SpectralOutside s =>
      (85 / 84 : ℝ) * (canonicalNode i.1).re) :=
    hre.mul_left (85 / 84 : ℝ)
  calc
    (∑' i : SpectralOutside s, ‖canonicalNode i.1‖) ≤
        ∑' i : SpectralOutside s,
          (85 / 84 : ℝ) * (canonicalNode i.1).re :=
      hnorm.tsum_le_tsum
        (fun i => canonicalNode_norm_le_coneRe i.1) hscaled
    _ = (85 / 84 : ℝ) *
        ∑' i : SpectralOutside s, (canonicalNode i.1).re := by
      rw [tsum_mul_left]
    _ = (85 / 84 : ℝ) * coneResidualReal s := by
      rw [outside_re_tsum_eq_residual s]
    _ = coneResidualBound s := rfl

/-- Every finite canonical-node set canonically supplies geometric spectral
tail data; its radius and mass are both the W9 residual cone budget. -/
def coneSpectralTailData (s : Finset ActualPairIndex) :
    StrongPNTSpectralTailData where
  included := s
  radius := coneResidualBound s
  mass := coneResidualBound s
  radius_nonneg := coneResidualBound_nonneg s
  mass_nonneg := coneResidualBound_nonneg s
  outside_norm_le := outside_norm_le_coneResidualBound s
  outside_mass_le := outside_norm_tsum_le_coneResidualBound s

/-- The W9 cone turns a finite canonical set into a semantic Strong-PNT moment
enclosure without any separately supplied infinite tail field. -/
def coneMomentEnclosure (s : Finset ActualPairIndex) :
    StrongPNTMomentEnclosure :=
  (coneSpectralTailData s).toMomentEnclosure

/-- Exact geometric moment error generated by a finite canonical set. -/
theorem coneMomentEnclosure_error
    (s : Finset ActualPairIndex) (N : ℕ) :
    |actualNormalizedMoment N - coneMomentEnclosure s |>.approximation N| ≤
      coneResidualBound s ^ (N + 1) := by
  have h := (coneSpectralTailData s).encloses_actual_moment N
  simpa only [coneMomentEnclosure, coneSpectralTailData,
    StrongPNTSpectralTailData.toMomentEnclosure, pow_succ, mul_comm] using h

/-- A finite canonical set whose induced enclosure satisfies the quantitative
window recurrence closes literal native RH. -/
theorem nativeRH_of_conePrefix_telescoping
    (s : Finset ActualPairIndex) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction
      (coneMomentEnclosure s) 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTTelescopingFromTen (coneMomentEnclosure s) A hcontract

end SmollReemanian
