import SmollReemanian.BernsteinEnergyWindow
import RH_HilbertLimit.ActualXi
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact one-free-moment Bernstein energy bridge

All algebraic claims quantify over arbitrary real moment sequences.
In the actual-xi specialization, the degree-N moment is the pre-existing
actualNormalizedMoment N, NOT an adjustable free variable.

Prepared by static inspection; external Lean 4.33.0 exact-type and axiom
verification is required before assigning A-tier status.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- A general finite Bernstein row depends affinely on its highest moment. -/
theorem BERNSTEIN_ONE_MOMENT_AFFINE
    (u : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) (t : ℝ) :
    bernsteinWeight (fun k => if k = N then t else u k) N j =
      nextBernsteinBaseline u N j + bernsteinLeadingCoeff N j * t := by
  have hprefix (v : ℝ) :
      (∑ r ∈ Finset.range (N - j),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          (if j + r = N then v else u (j + r))) =
      (∑ r ∈ Finset.range (N - j),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          u (j + r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrlt : r < N - j := Finset.mem_range.mp hr
    have hne : j + r ≠ N := by omega
    simp [hne]
  have hsplit (v : ℝ) :
      (∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          (if j + r = N then v else u (j + r))) =
      (∑ r ∈ Finset.range (N - j),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          u (j + r)) + (-1 : ℝ) ^ (N - j) * v := by
    rw [Finset.sum_range_succ]
    rw [hprefix v]
    have htop : j + (N - j) = N := by omega
    simp [htop]
  simp only [nextBernsteinBaseline, bernsteinLeadingCoeff, bernsteinWeight]
  rw [hsplit t, hsplit 0]
  ring

/-- Exact finite quadratic energy for a one-free-moment row. -/
theorem BERNSTEIN_ENERGY_ONE_MOMENT_AFFINE
    (u : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (N + 1),
      (bernsteinWeight (fun k => if k = N then t else u k) N j) ^ 2) =
      bernsteinEnergyWindowProxy u N t := by
  unfold bernsteinEnergyWindowProxy affineEnergy
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by
    have hjlt : j < N + 1 := Finset.mem_range.mp hj
    omega
  rw [BERNSTEIN_ONE_MOMENT_AFFINE u N j hjN t]

/-- The actual Nth moment is fixed, not a certificate input. -/
theorem BERNSTEIN_ENERGY_ACTUAL_MOMENT_PROXY
    (u : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (bernsteinWeight u N j) ^ 2) =
      bernsteinEnergyWindowProxy u N (u N) := by
  have heq :
      (fun k : ℕ => if k = N then u N else u k) = u := by
    funext k
    by_cases hk : k = N
    · simp [hk]
    · simp [hk]
  simpa only [heq] using BERNSTEIN_ENERGY_ONE_MOMENT_AFFINE u N (u N)

/-- The exact xi/zeta normalized-moment energy, without any bound claim. -/
theorem BERNSTEIN_ENERGY_ACTUAL_XI (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (actualWeight N j) ^ 2) =
      bernsteinEnergyWindowProxy actualNormalizedMoment N
        (actualNormalizedMoment N) := by
  simpa only [actualWeight] using
    BERNSTEIN_ENERGY_ACTUAL_MOMENT_PROXY actualNormalizedMoment N

/-- The degree-ten leading quadratic coefficient is the central binomial number. -/
theorem BERNSTEIN_ENERGY_TEN_LEADING_COEFF :
    coeffEnergy (Finset.range (10 + 1)) (bernsteinLeadingCoeff 10) =
      (184756 : ℝ) := by
  norm_num [coeffEnergy, bernsteinLeadingCoeff, Nat.choose,
    Finset.sum_range_succ]

/-- An exact degree-ten window for the actual xi moment, with no inequality
premise on the fixed value u_10. -/
theorem BERNSTEIN_ENERGY_WINDOW_ACTUAL_TEN :
    (∑ j ∈ Finset.range 11, (actualWeight 10 j) ^ 2) =
      bernsteinEnergyWindowProxy actualNormalizedMoment 10
        (actualNormalizedMoment 10) :=
  BERNSTEIN_ENERGY_ACTUAL_XI 10

end SmollReemanian
