import RH_HilbertLimit.AnalyticClosure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Nlinarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential Bernstein energy as the bridge to actual RH

This standalone finite-energy bridge is a staged midpoint in the lead's
dyadic-energy handoff. It does not assume or construct the dyadic energy
envelope. It proves that subexponential growth of the literal sum of squares
of the actual Bernstein row would imply native Mathlib RH. The reverse
implication is also conditional on RH, as explicitly stated.

Prepared by static inspection only. Lean compilation and theorem-level
transitive axiom auditing must run in matching authorized external CI.
No local Lean/Lake or local kernel audit was performed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Squared l² energy of one exact Bernstein row. -/
def subexpBridgeEnergy (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (bernsteinWeight u N j) ^ 2

/-- Cauchy-Schwarz, for any real moment sequence. -/
theorem subexpBridge_variation_sq_le_energy (u : ℕ → ℝ) (N : ℕ) :
    (rowVariation u N) ^ 2 ≤
      ((N : ℝ) + 1) * subexpBridgeEnergy u N := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := Finset.range (N + 1))
    (f := fun j => |bernsteinWeight u N j|)
  simpa only [rowVariation, subexpBridgeEnergy,
    Finset.card_range, Nat.cast_add, Nat.cast_one, sq_abs] using h

/-- The sum of squares is at most the square of the absolute sum. -/
theorem subexpBridge_energy_le_variation_sq (u : ℕ → ℝ) (N : ℕ) :
    subexpBridgeEnergy u N ≤ (rowVariation u N) ^ 2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.range (N + 1))
    (f := fun j => |bernsteinWeight u N j|)
    (by
      intro j hj
      exact abs_nonneg _)
  simpa only [subexpBridgeEnergy, rowVariation, sq_abs] using h

/-- Absorb a linear factor into an exponential of any positive rate. -/
theorem subexpBridge_linear_le_exp (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ((N : ℝ) + 1) ≤
      (1 + r⁻¹) * Real.exp (r * (N : ℝ)) := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hprod : 0 ≤ r * (N : ℝ) := mul_nonneg hr.le hn
  have hid : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hlin : ((N : ℝ) + 1) ≤
      (1 + r⁻¹) * (1 + r * (N : ℝ)) := by
    calc
      _ ≤ ((N : ℝ) + 1) + r * (N : ℝ) + r⁻¹ := by linarith
      _ = (r⁻¹ * r) * (N : ℝ) + 1 +
            r * (N : ℝ) + r⁻¹ := by rw [hid]
      _ = (1 + r⁻¹) * (1 + r * (N : ℝ)) := by ring
  calc
    _ ≤ (1 + r⁻¹) * (1 + r * (N : ℝ)) := hlin
    _ ≤ (1 + r⁻¹) * Real.exp (r * (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · simpa only [add_comm] using
          Real.add_one_le_exp (r * (N : ℝ))
      · exact add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hi

/-- The subexponential energy hypothesis is mathematical all-order input,
not an accepted finite checker or a constructible xi estimate. -/
theorem SUBEXPONENTIAL_ENERGY_IMPLIES_VARIATION
    (u : ℕ → ℝ) (hu0 : u 0 = 1)
    (hE : Subexponential (subexpBridgeEnergy u)) :
    Subexponential (rowVariation u) := by
  intro ε hε
  have hr : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, hBound⟩ := hE (ε / 2) hr
  have hInv : 0 ≤ (ε / 2)⁻¹ := inv_nonneg.mpr hr.le
  have hFactor : 0 < 1 + (ε / 2)⁻¹ := by linarith
  refine ⟨C * (1 + (ε / 2)⁻¹), mul_pos hC hFactor, ?_⟩
  intro N
  have hNpos : 0 ≤ (N : ℝ) + 1 := by positivity
  have hVone : 1 ≤ rowVariation u N :=
    one_le_rowVariation u hu0 N
  have hVsq : rowVariation u N ≤ (rowVariation u N) ^ 2 := by
    nlinarith
  have hlinear := subexpBridge_linear_le_exp (ε / 2) hr N
  calc
    rowVariation u N ≤ (rowVariation u N) ^ 2 := hVsq
    _ ≤ ((N : ℝ) + 1) * subexpBridgeEnergy u N :=
      subexpBridge_variation_sq_le_energy u N
    _ ≤ ((N : ℝ) + 1) *
        (C * Real.exp ((ε / 2) * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (hBound N) hNpos
    _ = C * (((N : ℝ) + 1) *
        Real.exp ((ε / 2) * (N : ℝ))) := by ring
    _ ≤ C * (((1 + (ε / 2)⁻¹) *
        Real.exp ((ε / 2) * (N : ℝ))) *
        Real.exp ((ε / 2) * (N : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul_of_nonneg_right hlinear
        (Real.exp_pos _).le
    _ = (C * (1 + (ε / 2)⁻¹)) *
        Real.exp (ε * (N : ℝ)) := by
      calc
        C * (((1 + (ε / 2)⁻¹) *
          Real.exp ((ε / 2) * (N : ℝ))) *
          Real.exp ((ε / 2) * (N : ℝ))) =
          (C * (1 + (ε / 2)⁻¹)) *
          Real.exp (((ε / 2) * (N : ℝ)) +
            ((ε / 2) * (N : ℝ))) := by
              rw [Real.exp_add]
              ring
        _ = _ := by
          have htwice :
              ((ε / 2) * (N : ℝ)) +
                ((ε / 2) * (N : ℝ)) =
                  ε * (N : ℝ) := by ring
          rw [htwice]

/-- Native RH follows from the explicit subexponential energy hypothesis. -/
theorem ACTUAL_SUBEXPONENTIAL_ENERGY_IMPLIES_RH
    (hE : Subexponential
      (subexpBridgeEnergy actualNormalizedMoment)) :
    _root_.RiemannHypothesis := by
  apply canonical_actual_subexponential_iff_nativeRH.mp
  exact SUBEXPONENTIAL_ENERGY_IMPLIES_VARIATION
    actualNormalizedMoment actualNormalizedMoment_zero_unconditional hE

/-- Exact equivalence, with the same all-order energy input kept visible. -/
theorem ACTUAL_SUBEXPONENTIAL_ENERGY_IFF_RH :
    Subexponential (subexpBridgeEnergy actualNormalizedMoment) ↔
      _root_.RiemannHypothesis := by
  constructor
  · exact ACTUAL_SUBEXPONENTIAL_ENERGY_IMPLIES_RH
  · intro hRH
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro N
    have hV : rowVariation actualNormalizedMoment N = 1 :=
      (canonical_actual_all_variation_one_iff_nativeRH.mpr hRH) N
    have hEone : subexpBridgeEnergy actualNormalizedMoment N ≤ 1 := by
      simpa only [hV, one_pow] using
        (subexpBridge_energy_le_variation_sq actualNormalizedMoment N)
    calc
      subexpBridgeEnergy actualNormalizedMoment N ≤ 1 := hEone
      _ ≤ 1 * Real.exp (ε * (N : ℝ)) := by
        simpa only [one_mul] using
          (Real.one_le_exp_iff.mpr
            (mul_nonneg hε.le (Nat.cast_nonneg N)))

end SmollReemanian
