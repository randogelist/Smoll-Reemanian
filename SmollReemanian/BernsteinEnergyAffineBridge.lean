import SmollReemanian.BernsteinEnergyWindow
import Mathlib.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact one-free-moment Bernstein energy bridge

This module provides the missing algebraic identification between the generic
quadratic proxy and the actual polynomial functional's Bernstein coefficients.
It introduces no statement about the sign, magnitude, or special analytic
properties of the actual xi moments.

All proofs are candidate source awaiting authorized external Lean compilation,
exact theorem-type checking, and a fresh standard-only transitive axiom audit.
No local Lean or Lake execution has been performed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- The Nth Bernstein row is affine in its last ordinary input moment. -/
theorem BERNSTEIN_ONE_MOMENT_AFFINE (u : ℕ → ℝ) (N j : ℕ)
    (hj : j ≤ N) :
    bernsteinWeight u N j =
      nextBernsteinBaseline u N j + bernsteinLeadingCoeff N j * u N := by
  have hindex : j + (N - j) = N := Nat.add_sub_of_le hj
  have hprefix :
      (∑ r ∈ Finset.range (N - j),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + r)) =
      (∑ r ∈ Finset.range (N - j),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            (if j + r = N then 0 else u (j + r))) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hlt : r < N - j := Finset.mem_range.mp hr
    have hneq : j + r ≠ N := by omega
    simp [hneq]
  have hsum :
      (∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + r)) =
      (∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            (if j + r = N then 0 else u (j + r))) +
      (-1 : ℝ) ^ (N - j) * u N := by
    simp only [Finset.sum_range_succ]
    rw [hprefix]
    simp [hindex]
  change (Nat.choose N j : ℝ) *
      (∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) * u (j + r)) =
      (Nat.choose N j : ℝ) *
        (∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            (if j + r = N then 0 else u (j + r))) +
      ((-1 : ℝ) ^ (N - j) * (Nat.choose N j : ℝ)) * u N
  rw [hsum]
  ring

/-- The coefficient of the last moment at the right endpoint is one. -/
theorem bernsteinLeadingCoeff_at_right (N : ℕ) :
    bernsteinLeadingCoeff N N = 1 := by
  simp [bernsteinLeadingCoeff]

/-- The quadratic coefficient is positive, using its rightmost square. -/
theorem bernsteinLeadingCoeff_energy_pos (N : ℕ) :
    0 < coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) := by
  have hlast :
      (bernsteinLeadingCoeff N N) ^ 2 ≤
      ∑ j ∈ Finset.range (N + 1), (bernsteinLeadingCoeff N j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (bernsteinLeadingCoeff N j))
      (Finset.mem_range.mpr (by omega))
  have hbound :
      (1 : ℝ) ≤ coeffEnergy (Finset.range (N + 1))
        (bernsteinLeadingCoeff N) := by
    simpa only [coeffEnergy, bernsteinLeadingCoeff_at_right, one_pow] using hlast
  exact lt_of_lt_of_le zero_lt_one hbound

/-- Actual row energy without a hidden minimizer or substituted moment. -/
def bernsteinEnergy (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (bernsteinWeight u N j) ^ 2

/-- The generic quadratic proxy equals the actual Nth Bernstein energy when
its free variable is fixed to the actual Nth ordinary moment. -/
theorem BERNSTEIN_ENERGY_EQ_PROXY (u : ℕ → ℝ) (N : ℕ) :
    bernsteinEnergy u N = bernsteinEnergyWindowProxy u N (u N) := by
  unfold bernsteinEnergy bernsteinEnergyWindowProxy affineEnergy
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by
    have := Finset.mem_range.mp hj
    omega
  rw [BERNSTEIN_ONE_MOMENT_AFFINE u N j hjN]

/-- Exact quadratic completion for the actual Bernstein row, with no
assumption about where its last moment lies in a favorable window. -/
theorem BERNSTEIN_ENERGY_WINDOW_ACTUAL (u : ℕ → ℝ) (N : ℕ) :
    bernsteinEnergy u N =
      (baseEnergy (Finset.range (N + 1)) (nextBernsteinBaseline u N) -
        crossEnergy (Finset.range (N + 1)) (nextBernsteinBaseline u N)
          (bernsteinLeadingCoeff N) ^ 2 /
        coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) +
      coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N) *
        (u N +
          crossEnergy (Finset.range (N + 1)) (nextBernsteinBaseline u N)
            (bernsteinLeadingCoeff N) /
          coeffEnergy (Finset.range (N + 1)) (bernsteinLeadingCoeff N)) ^ 2 := by
  rw [BERNSTEIN_ENERGY_EQ_PROXY]
  exact BERNSTEIN_ENERGY_WINDOW_GENERAL (Finset.range (N + 1))
    (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) (u N)
    (bernsteinLeadingCoeff_energy_pos N)

/-- The exact binomial-square coefficient at the first degree beyond W9. -/
theorem BERNSTEIN_ENERGY_COEFF_TEN :
    coeffEnergy (Finset.range 11) (bernsteinLeadingCoeff 10) = (184756 : ℝ) := by
  norm_num [coeffEnergy, bernsteinLeadingCoeff, Finset.sum_range_succ, Nat.choose]

end SmollReemanian
