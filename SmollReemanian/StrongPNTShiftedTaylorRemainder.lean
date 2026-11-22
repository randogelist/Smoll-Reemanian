import SmollReemanian.StrongPNTShiftedCauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit finite remainder for the shifted actual-xi Taylor series

The exact W9 Taylor transport from `z = 1` to `z = 0` and the radius-two
Cauchy coefficient estimate combine to give a terminating finite partial sum
with a geometric remainder.  A concrete boundary norm `C` remains visible.

No boundary certificate, Bernstein contraction, packet schedule, or RH witness
is constructed here.  Authorized source-matched external CI only.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- One normalized term in the exact Taylor transport from one to zero. -/
def actualShiftedTaylorTerm (n m : ℕ) : ℂ :=
  (m.factorial : ℂ)⁻¹ *
    ((-1 : ℂ) ^ m *
      iteratedDeriv (m + n) actualLogDerivative (1 : ℂ))

/-- The first `M` shifted Taylor terms. -/
def actualShiftedTaylorPartial (n M : ℕ) : ℂ :=
  ∑ m ∈ Finset.range M, actualShiftedTaylorTerm n m

/-- The exact center derivative is the sum of the normalized shifted terms. -/
theorem actualShiftedTaylorTerm_hasSum (n : ℕ) :
    HasSum (actualShiftedTaylorTerm n)
      (iteratedDeriv n actualLogDerivative 0) := by
  change HasSum
    (fun m : ℕ =>
      (m.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ m *
          iteratedDeriv (m + n) actualLogDerivative (1 : ℂ)))
    (iteratedDeriv n actualLogDerivative 0)
  exact actualLogDerivative_shiftedTaylor_hasSum n

/-- The error after the first `M` terms is exactly the shifted infinite tail. -/
theorem actualShiftedTaylor_remainder_eq_tsum (n M : ℕ) :
    iteratedDeriv n actualLogDerivative 0 -
        actualShiftedTaylorPartial n M =
      ∑' i : ℕ, actualShiftedTaylorTerm n (i + M) := by
  have hs := (actualShiftedTaylorTerm_hasSum n).summable
  have hsplit := hs.sum_add_tsum_nat_add M
  have htotal := (actualShiftedTaylorTerm_hasSum n).tsum_eq
  unfold actualShiftedTaylorPartial
  rw [← htotal, ← hsplit]
  ring

/-- A radius-two boundary norm turns the finite Taylor truncation into the
explicit geometric remainder `2 C / 2^M`. -/
theorem actualShiftedTaylor_remainder_norm_le
    (n M : ℕ) (C : ℝ)
    (hC : ∀ z ∈ Metric.sphere (1 : ℂ) 2,
      ‖iteratedDeriv n actualLogDerivative z‖ ≤ C) :
    ‖iteratedDeriv n actualLogDerivative 0 -
        actualShiftedTaylorPartial n M‖ ≤
      2 * C / (2 : ℝ) ^ M := by
  rw [actualShiftedTaylor_remainder_eq_tsum]
  have hs : Summable (actualShiftedTaylorTerm n) :=
    (actualShiftedTaylorTerm_hasSum n).summable
  have hshift : Summable (fun i : ℕ =>
      actualShiftedTaylorTerm n (i + M)) :=
    (summable_nat_add_iff M).2 hs
  have hmajor : Summable (fun i : ℕ =>
      ((1 : ℝ) / 2) ^ i * (C / (2 : ℝ) ^ M)) :=
    Summable.mul_right _ summable_geometric_two
  have hbound : ∀ i : ℕ,
      ‖actualShiftedTaylorTerm n (i + M)‖ ≤
        ((1 : ℝ) / 2) ^ i * (C / (2 : ℝ) ^ M) := by
    intro i
    calc
      ‖actualShiftedTaylorTerm n (i + M)‖ ≤
          C / (2 : ℝ) ^ (i + M) := by
        change ‖(((i + M).factorial : ℂ)⁻¹) *
          ((-1 : ℂ) ^ (i + M) *
            iteratedDeriv (i + M + n) actualLogDerivative (1 : ℂ))‖ ≤
          C / (2 : ℝ) ^ (i + M)
        exact actualLogDerivative_shiftedTaylorTerm_norm_le
          n (i + M) C hC
      _ = ((1 : ℝ) / 2) ^ i * (C / (2 : ℝ) ^ M) := by
        rw [pow_add, div_pow]
        norm_num only [one_pow]
        field_simp [pow_ne_zero]
  calc
    ‖∑' i : ℕ, actualShiftedTaylorTerm n (i + M)‖ ≤
        ∑' i : ℕ, ‖actualShiftedTaylorTerm n (i + M)‖ :=
      norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑' i : ℕ,
        ((1 : ℝ) / 2) ^ i * (C / (2 : ℝ) ^ M) :=
      hshift.norm.tsum_le_tsum hbound hmajor
    _ = (∑' i : ℕ, ((1 : ℝ) / 2) ^ i) *
        (C / (2 : ℝ) ^ M) := tsum_mul_right
    _ = 2 * (C / (2 : ℝ) ^ M) := by
      rw [tsum_geometric_two]
    _ = 2 * C / (2 : ℝ) ^ M := by ring

end SmollReemanian
