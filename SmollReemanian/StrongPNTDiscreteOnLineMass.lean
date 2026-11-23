import SmollReemanian.StrongPNTOnLineMassSaturation
import SmollReemanian.StrongPNTRationalDiscreteSchedule
import Mathlib.Tactic.Linarith

/-!
# Discrete all-k on-line canonical mass schedule

The W9 cone gives every canonical node strictly positive real mass and the
whole canonical family has real mass one.  The existing continuous cofinal
criterion asks for a finite set of independently certified on-line nodes
carrying mass at least `1 - epsilon` for every positive real `epsilon`.

This file replaces that real quantifier by the countable targets

    1 - 1 / k,

for positive natural `k`.  It is the smallest all-k witness interface currently
available: no Bernstein row, moment box, tail radius, or rate packet is needed.
The finite on-line node sets and their actual mass lower bounds remain an open
semantic input; no such generator is constructed here.

Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- At every positive integer precision, finitely many independently certified
on-line canonical nodes carry all but `1 / k` of the real canonical mass. -/
def DiscreteCofinalOnLineCanonicalMass : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ s : Finset ActualPairIndex,
      (∀ i ∈ s, (canonicalNode i).im = 0) ∧
      1 - (1 : ℝ) / k ≤ ∑ i ∈ s, (canonicalNode i).re

/-- The countable all-k schedule supplies the existing real-epsilon cofinal
mass criterion. -/
theorem cofinalOnLineCanonicalMass_of_discrete
    (h : DiscreteCofinalOnLineCanonicalMass) :
    CofinalOnLineCanonicalMass := by
  intro ε hε
  obtain ⟨k, hkpos, _hk0, hsmall⟩ :=
    exists_discrete_precision_index 0 ε hε
  obtain ⟨s, hline, hmass⟩ := h k hkpos
  refine ⟨s, hline, ?_⟩
  linarith

/-- A sound finite on-line mass certificate at every integer precision closes
the literal Mathlib Riemann hypothesis through the existing W9 mass argument. -/
theorem nativeRH_of_discreteCofinalOnLineCanonicalMass
    (h : DiscreteCofinalOnLineCanonicalMass) :
    _root_.RiemannHypothesis :=
  nativeRH_of_cofinalOnLineCanonicalMass
    (cofinalOnLineCanonicalMass_of_discrete h)

end SmollReemanian
