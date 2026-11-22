import SmollReemanian.StrongPNTConePrefix
import Mathlib.Tactic.Linarith

/-!
# W9 positive-mass saturation by certified on-line canonical zeros

The W9 cone plus nonvanishing of every actual canonical node makes
its real coordinate strictly positive. Total real mass is one.

Consequently, if arbitrarily high fractions of this mass can be
accounted for by finitely many individually certified real canonical
nodes, then all canonical nodes must be real, hence literal RH.

This is a conditional alternative to the Bernstein cofinal-window
search. The cofinal finite on-line zero generator is a visible open
analytic/computational input; it is NOT constructed here.

No local Lean/Lake execution or kernel audit. External CI only.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- The W9 cone gives strict positive real mass to every actual
normalized canonical node, because none of the nodes is zero. -/
theorem canonicalNode_re_pos_of_w9 (i : ActualPairIndex) :
    0 < (canonicalNode i).re := by
  have hn : 0 ≤ (canonicalNode i).re :=
    canonicalNode_re_nonneg_of_w9 i
  by_contra hnot
  have hzero : (canonicalNode i).re = 0 :=
    le_antisymm (le_of_not_gt hnot) hn
  have hc := W9Certificate.canonicalNode_cone i
  rw [hzero] at hc
  have habs : |(canonicalNode i).im| = 0 := by
    have ha := abs_nonneg (canonicalNode i).im
    linarith
  have him : (canonicalNode i).im = 0 := abs_eq_zero.mp habs
  have hq : canonicalNode i = 0 := by
    apply Complex.ext
    · simpa using hzero
    · simpa using him
  exact canonicalNode_ne_zero i hq

/-- Cofinal finite mass saturation by nodes whose imaginary parts are
independently proved zero. Neither membership nor cofinality is supplied
by the finite W9 seed alone. -/
def CofinalOnLineCanonicalMass : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ s : Finset ActualPairIndex,
      (∀ i ∈ s, (canonicalNode i).im = 0) ∧
      1 - ε ≤ ∑ i ∈ s, (canonicalNode i).re

/-- A hypothetical off-line canonical node carries a fixed positive
real mass, contradicting arbitrarily tight finite real-node saturation. -/
theorem canonicalNode_all_real_of_cofinalOnLineMass
    (h : CofinalOnLineCanonicalMass) :
    ∀ i : ActualPairIndex, (canonicalNode i).im = 0 := by
  intro i
  by_contra hnot
  have hpositive : 0 < (canonicalNode i).re :=
    canonicalNode_re_pos_of_w9 i
  let ε : ℝ := (canonicalNode i).re / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨s, hs, hmass⟩ := h ε hε
  have hiNot : i ∉ s := by
    intro his
    exact hnot (hs i his)
  have hiOut : i ∈ (s : Set ActualPairIndex)ᶜ := by
    simpa using hiNot
  have hbound : (canonicalNode i).re ≤ coneResidualReal s :=
    outside_re_le_residual s ⟨i, hiOut⟩
  have hres : coneResidualReal s ≤ ε := by
    unfold coneResidualReal
    linarith
  dsimp [ε] at hres
  linarith

/-- Uniformly certifying finite on-line spectral mass to arbitrary
precision would prove the *actual* Mathlib RH. This theorem does
not construct those certificates. -/
theorem nativeRH_of_cofinalOnLineCanonicalMass
    (h : CofinalOnLineCanonicalMass) :
    _root_.RiemannHypothesis := by
  have hreal := canonicalNode_all_real_of_cofinalOnLineMass h
  have hsegment : ∀ i : ActualPairIndex,
      (canonicalNode i).im = 0 ∧
      0 ≤ (canonicalNode i).re := by
    intro i
    exact ⟨hreal i, (canonicalNode_re_pos_of_w9 i).le⟩
  apply actualCanonicalCalibration.nodes_nonnegative_iff_nativeRH.mp
  simpa only [actualCanonicalCalibration, canonicalCalibration,
    canonicalCalibration_of_moment_identities] using hsegment

end SmollReemanian
