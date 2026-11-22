import SmollReemanian.StrongPNTGeometricBinomial
import SmollReemanian.StrongPNTCofinalSqueeze
import Mathlib.Tactic.Linarith

/-!
# Cofinal geometric spectral squeeze for the actual xi Bernstein variation

This source supplies the exact transfer from finite spectral-prefix moments
plus geometric error radii to the actual Bernstein row variation.

The cofinal near-one certificate is a visible all-order obligation.
It has not been derived from classical Strong-PNT, a finite zero checker,
or the W9 cone alone. A successfully checked future finite input must
provide an independent rule satisfying that cofinal obligation.

Only external source-matched CI may verify the source.
No local Lean, Lake, or kernel audit.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Generic two-sided moment errors produce a finite absolute-value bound
on the unchanged actual xi Bernstein variation. -/
theorem actualVariation_le_nominal_plus_binomial_error
    (D : StrongPNTMomentEnclosure) (N : ℕ) :
    actualVariation N ≤
      rowVariation D.approximation N +
        ∑ j ∈ Finset.range (N + 1), bernsteinMomentError D.error N j := by
  change
    (∑ j ∈ Finset.range (N + 1),
      |bernsteinWeight actualNormalizedMoment N j|) ≤
    (∑ j ∈ Finset.range (N + 1),
      |bernsteinWeight D.approximation N j|) +
      ∑ j ∈ Finset.range (N + 1), bernsteinMomentError D.error N j
  calc
    _ ≤ ∑ j ∈ Finset.range (N + 1),
        (|bernsteinWeight D.approximation N j| +
          bernsteinMomentError D.error N j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j ≤ N := by
        have hjlt := Finset.mem_range.mp hj
        omega
      have hdiff := bernsteinWeight_error_of_prefix
        actualNormalizedMoment D.approximation D.error N j hjN
          (fun k hk => D.encloses_actual_moment k)
      have htriangle :
          |bernsteinWeight actualNormalizedMoment N j| ≤
            |bernsteinWeight actualNormalizedMoment N j -
              bernsteinWeight D.approximation N j| +
              |bernsteinWeight D.approximation N j| := by
        calc
          |bernsteinWeight actualNormalizedMoment N j| =
              |(bernsteinWeight actualNormalizedMoment N j -
                bernsteinWeight D.approximation N j) +
                bernsteinWeight D.approximation N j| := by
                  rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
      linarith
    _ = _ := by rw [Finset.sum_add_distrib]

/-- Finite canonical spectral prefixes produce a fully explicit geometric
row-variation error, with no completeness assumption on the prefix. -/
theorem actualVariation_le_cone_nominal_plus_geometric
    (s : Finset ActualPairIndex) (N : ℕ) :
    actualVariation N ≤
      rowVariation (coneMomentEnclosure s).approximation N +
        coneResidualBound s * (1 + 2 * coneResidualBound s) ^ N := by
  have h := actualVariation_le_nominal_plus_binomial_error
    (coneMomentEnclosure s) N
  rw [coneMomentEnclosure_error_eq_geometric s,
    sum_bernsteinMomentError_geometric] at h
  exact h

/-- A cofinal series of finite, independently certified nominal spectral
rows that approaches the total mass one implies literal RH.

It remains an explicit semantic premise, not a constructed finite checker
or a consequence of bare Strong-PNT. -/
def CofinalGeometricSpectralSqueeze : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (s : Finset ActualPairIndex),
      n ≤ N ∧
        rowVariation (coneMomentEnclosure s).approximation N +
          coneResidualBound s *
            (1 + 2 * coneResidualBound s) ^ N ≤ 1 + ε

/-- The future cofinal spectral certificate feeds the verified monotone
variation squeeze and closes the actual Mathlib RH proposition. -/
theorem nativeRH_of_cofinalGeometricSpectralSqueeze
    (h : CofinalGeometricSpectralSqueeze) :
    _root_.RiemannHypothesis := by
  apply nativeRH_of_cofinal_actualVariation_near_one
  intro n ε hε
  obtain ⟨N, s, hn, hnominal⟩ := h n ε hε
  exact ⟨N, hn,
    (actualVariation_le_cone_nominal_plus_geometric s N).trans hnominal⟩

end SmollReemanian
