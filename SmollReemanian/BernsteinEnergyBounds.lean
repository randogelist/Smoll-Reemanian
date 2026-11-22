import RH_HilbertLimit.ZeroBudgetCandidate
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/-!
# Bernstein energy and variation: finite Cauchy-Schwarz boundaries

Prepared only. No local Lean/Lake execution or kernel audit.
All actual-xi conclusions below retain their explicit RH hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

def bernsteinEnergy (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (bernsteinWeight u N j) ^ 2

theorem BERNSTEIN_ENERGY_LE_VARIATION_SQ (u : ℕ → ℝ) (N : ℕ) :
    bernsteinEnergy u N ≤ (rowVariation u N) ^ 2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.range (N + 1))
    (f := fun j => |bernsteinWeight u N j|)
    (by
      intro j hj
      exact abs_nonneg _)
  simpa only [bernsteinEnergy, rowVariation, sq_abs] using h

theorem BERNSTEIN_VARIATION_SQ_LE_CARD_ENERGY (u : ℕ → ℝ) (N : ℕ) :
    (rowVariation u N) ^ 2 ≤ (N + 1 : ℝ) * bernsteinEnergy u N := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := Finset.range (N + 1))
    (f := fun j => |bernsteinWeight u N j|)
  simpa only [rowVariation, bernsteinEnergy, Finset.card_range,
    Nat.cast_add, Nat.cast_one, sq_abs] using h

theorem BERNSTEIN_UNIT_MASS_ENERGY_LOWER (u : ℕ → ℝ)
    (h0 : u 0 = 1) (N : ℕ) :
    (1 : ℝ) ≤ (N + 1 : ℝ) * bernsteinEnergy u N := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := Finset.range (N + 1))
    (f := fun j => bernsteinWeight u N j)
  have hm := sum_bernsteinWeight_eq_one u h0 N
  rw [hm] at h
  simpa only [one_pow, bernsteinEnergy, Finset.card_range,
    Nat.cast_add, Nat.cast_one] using h

theorem BERNSTEIN_ENERGY_LE_ONE_OF_ROW_POS
    (u : ℕ → ℝ) (h0 : u 0 = 1) (N : ℕ)
    (hpos : ∀ j : ℕ, j ≤ N → 0 ≤ bernsteinWeight u N j) :
    bernsteinEnergy u N ≤ 1 := by
  have hvar : rowVariation u N = 1 := by
    apply (rowVariation_eq_one_iff u h0 N).mpr
    intro j hj
    exact hpos j (by
      have := Finset.mem_range.mp hj
      omega)
  have he := BERNSTEIN_ENERGY_LE_VARIATION_SQ u N
  simpa only [hvar, one_pow] using he

theorem BERNSTEIN_ENERGY_DYADIC_OF_NATIVE_RH
    (hRH : _root_.RiemannHypothesis) (N : ℕ) :
    bernsteinEnergy actualNormalizedMoment (2 * N) ≤
      (N + 1 : ℝ) * bernsteinEnergy actualNormalizedMoment N := by
  have h0 : actualNormalizedMoment 0 = 1 :=
    actualNormalizedMoment_zero_unconditional
  have hpos := canonical_actual_weights_nonnegative_iff_nativeRH.mpr hRH
  have hupper : bernsteinEnergy actualNormalizedMoment (2 * N) ≤ 1 :=
    BERNSTEIN_ENERGY_LE_ONE_OF_ROW_POS actualNormalizedMoment h0 (2 * N)
      (fun j hj => hpos (2 * N) j hj)
  have hlower : (1 : ℝ) ≤
      (N + 1 : ℝ) * bernsteinEnergy actualNormalizedMoment N :=
    BERNSTEIN_UNIT_MASS_ENERGY_LOWER actualNormalizedMoment h0 N
  exact le_trans hupper hlower

end SmollReemanian
