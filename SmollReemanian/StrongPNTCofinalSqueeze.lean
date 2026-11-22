import SmollReemanian.StrongPNTFiniteRowPresieve
import Mathlib.Tactic.Linarith

/-!
# Cofinal dual-squeeze principle for actual Bernstein variation

The Bernstein variation sequence is monotone and bounded below by one.
Consequently it suffices to find arbitrarily late, arbitrarily tight
upper certificates for its value one. No row-by-row flux recurrence or
exact cap-one energy bound at every intermediate degree is necessary.

The cofinal upper-bound premise remains an explicit mathematical
obligation. This does not construct a strong-PNT prime input,
finite witness, or unconditional RH proof.

This source is prepared for external source-matched Lean verification
only. No local Lean/Lake execution or kernel audit.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- Arbitrarily late indices admit arbitrarily accurate upper
bounds approaching the normalized row mass one. -/
def CofinalNearOne (V : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, n ≤ N ∧ V N ≤ 1 + ε

/-- In a monotone normalized Bernstein variation, arbitrarily late
near-one upper bounds squeeze every row exactly to one. -/
theorem all_rowVariation_one_of_cofinalNearOne
    (u : ℕ → ℝ) (hu : u 0 = 1)
    (h : CofinalNearOne (rowVariation u)) :
    ∀ n : ℕ, rowVariation u n = 1 := by
  intro n
  have hle : rowVariation u n ≤ 1 := by
    by_contra hnot
    have hgt : 1 < rowVariation u n := lt_of_not_ge hnot
    let ε : ℝ := (rowVariation u n - 1) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨N, hnN, hbound⟩ := h n ε hε
    have hmono := rowVariation_monotone u hnN
    dsimp [ε] at hbound
    linarith
  exact le_antisymm hle (one_le_rowVariation u hu n)

/-- Cofinal variation squeeze for literal actual xi moments implies
the unchanged Mathlib Riemann Hypothesis, with no other semantic input. -/
theorem nativeRH_of_cofinal_actualVariation_near_one
    (h : CofinalNearOne actualVariation) :
    _root_.RiemannHypothesis := by
  apply canonical_actual_all_variation_one_iff_nativeRH.mp
  exact all_rowVariation_one_of_cofinalNearOne
    actualNormalizedMoment actualNormalizedMoment_zero_unconditional h

end SmollReemanian
