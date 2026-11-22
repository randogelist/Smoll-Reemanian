import SmollReemanian.BernsteinEnergyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform quadratic Bernstein energy criterion for actual xi moments

A uniform energy cap for the literal actualNormalizedMoment implies
Subexponential actualVariation, hence literal Mathlib RiemannHypothesis.
The cap is an EXPLICIT MATHEMATICAL PREMISE and is not constructed here.

No local Lean/Lake compilation or local kernel audit. External CI only.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- The scalar polynomial factor is bounded by a positive exponential with
a constant that may depend on its rate. -/
theorem linear_growth_le_exp_rate (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ((n : ℝ) + 1) ≤ (1 + ε⁻¹) * Real.exp (ε * (n : ℝ)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le hn
  have hi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hid : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have hlin : ((n : ℝ) + 1) ≤ (1 + ε⁻¹) * (1 + ε * (n : ℝ)) := by
    calc
      _ ≤ ((n : ℝ) + 1) + ε * (n : ℝ) + ε⁻¹ := by linarith
      _ = (ε⁻¹ * ε) * (n : ℝ) + 1 + ε * (n : ℝ) + ε⁻¹ := by
        rw [hid, one_mul]
      _ = (1 + ε⁻¹) * (1 + ε * (n : ℝ)) := by ring
  calc
    _ ≤ (1 + ε⁻¹) * (1 + ε * (n : ℝ)) := hlin
    _ ≤ (1 + ε⁻¹) * Real.exp (ε * (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · simpa only [add_comm] using Real.add_one_le_exp (ε * (n : ℝ))
      · exact add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hi

/-- A proven uniform energy bound for the actual xi sequence would close RH.
No such bound is supplied by this theorem. -/
theorem BERNSTEIN_UNIFORM_ENERGY_IMPLIES_RH
    (M : ℝ) (hM : 0 < M)
    (hE : ∀ n : ℕ, bernsteinEnergy actualNormalizedMoment n ≤ M) :
    _root_.RiemannHypothesis := by
  apply canonical_actual_subexponential_iff_nativeRH.mp
  intro ε hε
  have hRate : 0 < 1 + ε⁻¹ := by
    have hInv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
    linarith
  refine ⟨M * (1 + ε⁻¹), mul_pos hM hRate, ?_⟩
  intro n
  have hOne : 1 ≤ actualVariation n :=
    one_le_rowVariation actualNormalizedMoment
      actualNormalizedMoment_zero_unconditional n
  have hV0 : 0 ≤ actualVariation n := rowVariation_nonneg actualNormalizedMoment n
  have hSq : actualVariation n ≤ (actualVariation n) ^ 2 := by
    simpa only [pow_two, mul_one] using
      (mul_le_mul_of_nonneg_left hOne hV0)
  calc
    actualVariation n ≤ (actualVariation n) ^ 2 := hSq
    _ ≤ ((n : ℝ) + 1) * bernsteinEnergy actualNormalizedMoment n := by
      change (rowVariation actualNormalizedMoment n) ^ 2 ≤
        ((n : ℝ) + 1) * bernsteinEnergy actualNormalizedMoment n
      simpa only [Nat.cast_add, Nat.cast_one] using
        BERNSTEIN_VARIATION_SQ_LE_CARD_ENERGY actualNormalizedMoment n
    _ ≤ ((n : ℝ) + 1) * M :=
      mul_le_mul_of_nonneg_left (hE n) (by positivity)
    _ ≤ ((1 + ε⁻¹) * Real.exp (ε * (n : ℝ))) * M :=
      mul_le_mul_of_nonneg_right (linear_growth_le_exp_rate ε hε n) hM.le
    _ = (M * (1 + ε⁻¹)) * Real.exp (ε * (n : ℝ)) := by ring

/-- The all-degree uniform-energy criterion is an RH equivalence.
The forward implication still requires the displayed all-order energy bound. -/
theorem BERNSTEIN_UNIFORM_ENERGY_IFF_NATIVE_RH :
    (∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, bernsteinEnergy actualNormalizedMoment n ≤ M)
      ↔ _root_.RiemannHypothesis := by
  constructor
  · rintro ⟨M, hM, hE⟩
    exact BERNSTEIN_UNIFORM_ENERGY_IMPLIES_RH M hM hE
  · intro hRH
    refine ⟨1, by norm_num, ?_⟩
    intro n
    exact BERNSTEIN_ENERGY_LE_ONE_OF_ROW_POS
      actualNormalizedMoment actualNormalizedMoment_zero_unconditional n
      (fun j hj =>
        (canonical_actual_weights_nonnegative_iff_nativeRH.mpr hRH) n j hj)

end SmollReemanian
