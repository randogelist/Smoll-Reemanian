import SmollReemanian.BernsteinEnergyWindow
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import RH_HilbertLimit.ActualXi

/-!
# Exact Nth-moment Bernstein energy bridge

A formal Nth-moment replacement changes each Nth Bernstein weight affinely
with leading coefficient (-1)^(N-j) * choose N j. The source is the unchanged
actual Bernstein formula, not a surrogate polynomial or a numerical seed.

This bridge yields a finite quadratic-energy window for an arbitrary prescribed
moment sequence, including the actual xi moments by specialization. It does
NOT prove that the actual next moment lies within any particular energy cap.
Prepared by static inspection. External matched Lean CI and axiom audit required.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- Sum of squares of the exact Bernstein row associated with any moment data. -/
def bernsteinQuadraticEnergy (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), RH_HilbertLimit.bernsteinWeight u N j ^ 2

/-- The exact one-free-moment affine identity, with an arbitrary replacement t. -/
theorem bernsteinWeight_overwriteNth
    (u : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) (t : ℝ) :
    RH_HilbertLimit.bernsteinWeight
      (fun k => if k = N then t else u k) N j =
    nextBernsteinBaseline u N j + bernsteinLeadingCoeff N j * t := by
  have hsum (z : ℝ) :
      (∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          (if j + r = N then z else u (j + r))) =
      (∑ r ∈ Finset.range (N - j),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + r)) +
        (-1 : ℝ) ^ (N - j) * z := by
    rw [Finset.sum_range_succ]
    have hprefix :
        (∑ r ∈ Finset.range (N - j),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            (if j + r = N then z else u (j + r))) =
        (∑ r ∈ Finset.range (N - j),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + r)) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hne : j + r ≠ N := by
        have hrlt := Finset.mem_range.mp hr
        omega
      simp [hne]
    rw [hprefix]
    have hlast : j + (N - j) = N := by omega
    simp [hlast]
  change (Nat.choose N j : ℝ) *
      (∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          (if j + r = N then t else u (j + r))) =
      (Nat.choose N j : ℝ) *
        (∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            (if j + r = N then 0 else u (j + r))) +
      ((-1 : ℝ) ^ (N - j) * (Nat.choose N j : ℝ)) * t
  rw [hsum t, hsum 0]
  ring

/-- Exact identification of the finite energy proxy with the replaced row. -/
theorem bernsteinQuadraticEnergy_overwriteNth
    (u : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    bernsteinQuadraticEnergy
      (fun k => if k = N then t else u k) N =
    bernsteinEnergyWindowProxy u N t := by
  change (∑ j ∈ Finset.range (N + 1),
      RH_HilbertLimit.bernsteinWeight
        (fun k => if k = N then t else u k) N j ^ 2) =
    ∑ j ∈ Finset.range (N + 1),
      (nextBernsteinBaseline u N j + bernsteinLeadingCoeff N j * t) ^ 2
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by
    have hjlt := Finset.mem_range.mp hj
    omega
  rw [bernsteinWeight_overwriteNth u N j hjN t]

/-- Every coefficient-square sum is strictly positive: its final entry is 1. -/
theorem bernsteinLeadingCoeff_energy_pos (N : ℕ) :
    0 < coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) := by
  unfold coeffEnergy
  have hmem : N ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (by omega)
  have hsum :
      (bernsteinLeadingCoeff N N) ^ 2 ≤
        ∑ j ∈ Finset.range (N + 1), (bernsteinLeadingCoeff N j) ^ 2 :=
    Finset.single_le_sum
      (fun j hj => sq_nonneg (bernsteinLeadingCoeff N j)) hmem
  have hone : bernsteinLeadingCoeff N N = 1 := by
    simp [bernsteinLeadingCoeff]
  have hpositive : (0 : ℝ) < (bernsteinLeadingCoeff N N) ^ 2 := by
    rw [hone]
    norm_num
  exact lt_of_lt_of_le hpositive hsum

/-- Exact identification with the common energy definition. -/
theorem bernsteinQuadraticEnergy_eq_bernsteinEnergy (u : ℕ → ℝ) (N : ℕ) :
    bernsteinQuadraticEnergy u N = bernsteinEnergy u N := rfl

/-- The original Nth moment reconstructs the exact, rather than proxy, energy. -/
theorem bernsteinQuadraticEnergy_eq_proxy (u : ℕ → ℝ) (N : ℕ) :
    bernsteinQuadraticEnergy u N = bernsteinEnergyWindowProxy u N (u N) := by
  have hoverwrite : (fun k : ℕ => if k = N then u N else u k) = u := by
    funext k
    by_cases hk : k = N
    · simp [hk]
    · simp [hk]
  simpa only [hoverwrite] using
    (bernsteinQuadraticEnergy_overwriteNth u N (u N))

/-- Complete finite quadratic-window identity for the *original* Nth moment. -/
theorem BERNSTEIN_NTH_MOMENT_ENERGY_IDENTITY (u : ℕ → ℝ) (N : ℕ) :
    bernsteinQuadraticEnergy u N =
      (baseEnergy (Finset.range (N + 1)) (nextBernsteinBaseline u N) -
        crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) ^ 2 /
        coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) +
      coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) *
        (u N + crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) /
          coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) ^ 2 := by
  rw [bernsteinQuadraticEnergy_eq_proxy]
  exact BERNSTEIN_ENERGY_WINDOW_GENERAL
    (Finset.range (N + 1)) (nextBernsteinBaseline u N)
    (bernsteinLeadingCoeff N) (u N) (bernsteinLeadingCoeff_energy_pos N)

/-- Given any proposed cap, characterize the exact one-free-moment interval. -/
theorem BERNSTEIN_NTH_MOMENT_WINDOW_IFF
    (u : ℕ → ℝ) (N : ℕ) (cap : ℝ) :
    bernsteinQuadraticEnergy u N ≤ cap ↔
      coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) *
        (u N + crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) /
          coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) ^ 2 ≤
      cap - (baseEnergy (Finset.range (N + 1)) (nextBernsteinBaseline u N) -
        crossEnergy (Finset.range (N + 1))
          (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) ^ 2 /
        coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) := by
  rw [bernsteinQuadraticEnergy_eq_proxy]
  exact BERNSTEIN_ENERGY_WINDOW_IFF
    (Finset.range (N + 1)) (nextBernsteinBaseline u N)
    (bernsteinLeadingCoeff N) (u N) cap (bernsteinLeadingCoeff_energy_pos N)

/-- Exact rational leading-coefficient energy at degree ten. -/
theorem bernsteinLeadingCoeff_energy_ten :
    coeffEnergy (Finset.range 11) (bernsteinLeadingCoeff 10) = (184756 : ℝ) := by
  norm_num [coeffEnergy, bernsteinLeadingCoeff, Finset.sum_range_succ, Nat.choose]

/-- Constant energy from the actual first ten normalized xi moments. -/
def actualDegreeTenBase : ℝ :=
  baseEnergy (Finset.range 11)
    (nextBernsteinBaseline RH_HilbertLimit.actualNormalizedMoment 10)

/-- Cross coefficient using the actual moment prefix, independently of u_10. -/
def actualDegreeTenCross : ℝ :=
  crossEnergy (Finset.range 11)
    (nextBernsteinBaseline RH_HilbertLimit.actualNormalizedMoment 10)
    (bernsteinLeadingCoeff 10)

/-- The minimum of the formal degree-ten xi moment energy is nonnegative.
This does not assert that the actual tenth moment attains the minimum. -/
theorem actualDegreeTenMin_nonneg :
    0 ≤ actualDegreeTenBase - actualDegreeTenCross ^ 2 / 184756 := by
  have h := BERNSTEIN_ENERGY_MIN_NONNEG
    (Finset.range 11)
    (nextBernsteinBaseline RH_HilbertLimit.actualNormalizedMoment 10)
    (bernsteinLeadingCoeff 10) (bernsteinLeadingCoeff_energy_pos 10)
  simpa only [actualDegreeTenBase, actualDegreeTenCross,
    bernsteinLeadingCoeff_energy_ten, Nat.reduceAdd] using h

/-- Exact conditional degree-ten window for the unchanged actual xi moment.
No cap is supplied and no membership in a cap is asserted. -/
theorem BERNSTEIN_ENERGY_WINDOW_ACTUAL_TEN (cap : ℝ) :
    bernsteinQuadraticEnergy RH_HilbertLimit.actualNormalizedMoment 10 ≤ cap ↔
      (184756 : ℝ) *
        (RH_HilbertLimit.actualNormalizedMoment 10 +
          actualDegreeTenCross / 184756) ^ 2 ≤
      cap - (actualDegreeTenBase - actualDegreeTenCross ^ 2 / 184756) := by
  simpa only [actualDegreeTenBase, actualDegreeTenCross,
    Nat.reduceAdd, bernsteinLeadingCoeff_energy_ten] using
    (BERNSTEIN_NTH_MOMENT_WINDOW_IFF
      RH_HilbertLimit.actualNormalizedMoment 10 cap)

end SmollReemanian
