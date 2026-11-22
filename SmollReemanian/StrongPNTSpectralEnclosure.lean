import SmollReemanian.StrongPNTTelescoping
import RH_HilbertLimit.CanonicalPowerSums
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Strong-PNT spectral-prefix enclosure

The actual normalized moments are the exact canonical power sums.  Consequently,
a finite certified set of canonical zero nodes plus two tail bounds gives a
uniform geometric enclosure of every actual moment:

* every omitted node has norm at most `radius`;
* the sum of omitted node norms is at most `mass`.

The resulting error is `mass * radius ^ N` at moment order `N`.  This module
constructs the existing `StrongPNTMomentEnclosure` interface from those data.
It does not construct the finite zero set or prove the quantitative
Strong-PNT/zero-counting tail bounds; those remain explicit fields of the input.

No local Lean or Lake execution was performed.  External CI is the compiler
and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

abbrev ActualPairIndex := AngularMaster.ActualPairIndex

/-- Canonical indices omitted by a finite spectral set.  The definition is
literally Mathlib's complement subtype, so its finite-sum split applies without
an additional equivalence transport. -/
abbrev SpectralOutside (s : Finset ActualPairIndex) : Type :=
  ↥((s : Set ActualPairIndex)ᶜ)

/-- A finite canonical-node set together with uniform geometric tail data.
The fields are semantic source obligations; the later raw certificate will
encode the finite set and rational bounds separately. -/
structure StrongPNTSpectralTailData where
  included : Finset ActualPairIndex
  radius : ℝ
  mass : ℝ
  radius_nonneg : 0 ≤ radius
  mass_nonneg : 0 ≤ mass
  outside_norm_le :
    ∀ i : SpectralOutside included, ‖canonicalNode i.1‖ ≤ radius
  outside_mass_le :
    (∑' i : SpectralOutside included, ‖canonicalNode i.1‖) ≤ mass

namespace StrongPNTSpectralTailData

/-- Real part of the finite canonical power sum. -/
def approximation (D : StrongPNTSpectralTailData) (N : ℕ) : ℝ :=
  (∑ i ∈ D.included, canonicalNode i ^ (N + 1)).re

/-- Complex omitted canonical power sum. -/
def tail (D : StrongPNTSpectralTailData) (N : ℕ) : ℂ :=
  ∑' i : SpectralOutside D.included, canonicalNode i.1 ^ (N + 1)

/-- The omitted canonical power series is summable at every order. -/
theorem tail_summable (D : StrongPNTSpectralTailData) (N : ℕ) :
    Summable (fun i : SpectralOutside D.included =>
      canonicalNode i.1 ^ (N + 1)) := by
  exact (canonicalPowerSums N).summable.subtype _

/-- The finite set plus the omitted tail is the literal actual normalized
moment, viewed in the complex numbers. -/
theorem included_add_tail_eq_actualMoment
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    (∑ i ∈ D.included, canonicalNode i ^ (N + 1)) + D.tail N =
      (actualNormalizedMoment N : ℂ) := by
  have hsum := (canonicalPowerSums N).summable
  calc
    (∑ i ∈ D.included, canonicalNode i ^ (N + 1)) + D.tail N =
        ∑' i : ActualPairIndex, canonicalNode i ^ (N + 1) := by
      simpa [tail, SpectralOutside] using
        (hsum.sum_add_tsum_compl (s := D.included))
    _ = (actualNormalizedMoment N : ℂ) :=
      (canonicalPowerSums N).tsum_eq

/-- Exact real error identity for the finite spectral approximation. -/
theorem actualMoment_sub_approximation_eq_tail_re
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    actualNormalizedMoment N - D.approximation N = (D.tail N).re := by
  have h := congrArg Complex.re (D.included_add_tail_eq_actualMoment N)
  simp only [Complex.add_re, Complex.ofReal_re] at h
  change actualNormalizedMoment N -
      (∑ i ∈ D.included, canonicalNode i ^ (N + 1)).re = (D.tail N).re
  linarith

/-- Pointwise geometric domination of every omitted power. -/
theorem tail_term_norm_le
    (D : StrongPNTSpectralTailData) (N : ℕ)
    (i : SpectralOutside D.included) :
    ‖canonicalNode i.1 ^ (N + 1)‖ ≤
      D.radius ^ N * ‖canonicalNode i.1‖ := by
  have hpow : ‖canonicalNode i.1‖ ^ N ≤ D.radius ^ N :=
    pow_le_pow_left₀ (norm_nonneg _) (D.outside_norm_le i) N
  rw [norm_pow, pow_succ]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- The complex spectral tail has the uniform geometric bound. -/
theorem tail_norm_le
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    ‖D.tail N‖ ≤ D.mass * D.radius ^ N := by
  let I : Type := SpectralOutside D.included
  have hleft : Summable (fun i : I =>
      ‖canonicalNode i.1 ^ (N + 1)‖) :=
    (D.tail_summable N).norm
  have hmass : Summable (fun i : I => ‖canonicalNode i.1‖) :=
    canonicalNode_norm_summable.subtype _
  have hright : Summable (fun i : I =>
      D.radius ^ N * ‖canonicalNode i.1‖) :=
    hmass.mul_left (D.radius ^ N)
  have hsum :
      (∑' i : I, ‖canonicalNode i.1 ^ (N + 1)‖) ≤
        ∑' i : I, D.radius ^ N * ‖canonicalNode i.1‖ :=
    hleft.tsum_le_tsum (D.tail_term_norm_le N) hright
  calc
    ‖D.tail N‖ ≤ ∑' i : I, ‖canonicalNode i.1 ^ (N + 1)‖ := by
      exact norm_tsum_le_tsum_norm hleft
    _ ≤ ∑' i : I, D.radius ^ N * ‖canonicalNode i.1‖ := hsum
    _ = D.radius ^ N * ∑' i : I, ‖canonicalNode i.1‖ := by
      rw [tsum_mul_left]
    _ ≤ D.radius ^ N * D.mass :=
      mul_le_mul_of_nonneg_left D.outside_mass_le
        (pow_nonneg D.radius_nonneg N)
    _ = D.mass * D.radius ^ N := by ring

/-- The finite spectral set encloses the literal actual moment with a
geometric error radius. -/
theorem encloses_actual_moment
    (D : StrongPNTSpectralTailData) (N : ℕ) :
    |actualNormalizedMoment N - D.approximation N| ≤
      D.mass * D.radius ^ N := by
  rw [D.actualMoment_sub_approximation_eq_tail_re N]
  exact (Complex.abs_re_le_norm (D.tail N)).trans (D.tail_norm_le N)

/-- Canonical construction of the semantic Strong-PNT enclosure from a finite
spectral set and geometric tail bounds. -/
def toMomentEnclosure (D : StrongPNTSpectralTailData) :
    StrongPNTMomentEnclosure where
  approximation := D.approximation
  error := fun N => D.mass * D.radius ^ N
  error_nonneg := fun N =>
    mul_nonneg D.mass_nonneg (pow_nonneg D.radius_nonneg N)
  encloses_actual_moment := D.encloses_actual_moment

/-- A spectral tail whose enlarged approximations satisfy the quantitative
margin recurrence closes native RH through the checked telescoping layer. -/
theorem nativeRH_of_spectralTail_telescoping
    (D : StrongPNTSpectralTailData) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D.toMomentEnclosure 10 A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTTelescopingFromTen D.toMomentEnclosure A hcontract

end StrongPNTSpectralTailData

end SmollReemanian
