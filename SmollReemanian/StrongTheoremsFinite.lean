import SmollReemanian.GridCalibration
import SmollReemanian.FiniteObstruction
import SmollReemanian.CheckerGrammarNoGo
import SmollReemanian.WitnessCaller

/-!
# Stable finite W9 and calibration theorem batch

This facade exposes the largest already-verified finite algebraic block behind a
single import.  It contains no new witness, no hidden realization premise, and
no inference from the finite degree-nine prefix to an all-order statement.

Only source-matched external CI may compile and audit these declarations.
Local Lean and Lake execution remain forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian
namespace StrongTheorems
namespace Finite

open RH_HilbertLimit

/-- Exact falling-factorial calibration of every Bernstein row. -/
theorem factorialCalibration
    (u : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1),
      fallingNat j k * bernsteinWeight u N j) =
      fallingNat N k * u k :=
  bernstein_factorial_calibration u N k hk

/-- Exact ordinary second moment of the degree-nine Bernstein grid. -/
theorem gridNineSecondMoment (u : ℕ → ℝ) :
    gridMoment u 9 2 =
      (8 / 9 : ℝ) * u 2 + (1 / 9 : ℝ) * u 1 :=
  gridNine_second_moment u

/-- Perturbing only the tenth moment leaves every row through degree nine
unchanged. -/
theorem degreeTenPerturbationPreservesPrefix
    (u : ℕ → ℝ) (ε : ℝ) (N j : ℕ)
    (hN : N ≤ 9) (hj : j ≤ N) :
    bernsteinWeight (perturbTenth u ε) N j =
      bernsteinWeight u N j :=
  perturbTenth_preserves_rows u ε N j hN hj

/-- The exact degree-ten kernel is killed by the degree-ten to degree-nine
coarsening recurrence. -/
theorem degreeTenKernelCoarsening
    (j : ℕ) (hj : j ≤ 9) :
    ((10 : ℝ) - j) * degreeTenKernel j +
      ((j : ℝ) + 1) * degreeTenKernel (j + 1) = 0 :=
  degreeTenKernel_coarsening j hj

/-- The complete hypergeometric finite prefix has nonnegative Bernstein rows
through the W9 cutoff. -/
theorem hypergeomNineRowsNonnegative
    (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N) :
    0 ≤ bernsteinWeight hypergeomNine N j :=
  hypergeomNine_rows_nonneg N j hN hj

/-- Every Bernstein row of that finite prefix has exact variation one. -/
theorem hypergeomNineVariationOne
    (N : ℕ) (hN : N ≤ 9) :
    rowVariation hypergeomNine N = 1 :=
  hypergeomNine_rows_variation_one N hN

/-- The same finite prefix cannot be represented by an all-order positive
measure because its variance is negative. -/
theorem hypergeomNineNoPositiveRealization :
    ¬ Nonempty (PositiveRealization hypergeomNine) :=
  hypergeomNine_no_positiveRealization

/-- Degree-nine positivity alone does not force an all-order positive
realization. -/
theorem finitePrefixDoesNotImplyPositiveRealization :
    ¬ (∀ u : ℕ → ℝ, u 0 = 1 →
      (∀ N j : ℕ, N ≤ 9 → j ≤ N →
        0 ≤ bernsteinWeight u N j) →
      Nonempty (PositiveRealization u)) :=
  finite_prefix_does_not_imply_positiveRealization

/-- The committed finite W9 arithmetic seed is accepted by its literal finite
checker.  This is not acceptance of the later forward witness grammar. -/
theorem w9FiniteSeedAccepted :
    W9Certificate.check W9Certificate.w9 = true :=
  finiteSeedAccepted

/-- The legacy forward-witness checker grammar has no accepted inhabitant.
This records the obstruction rather than hiding it. -/
theorem noAcceptedLegacyForwardWitness :
    ¬ ∃ W : W9Certificate.Forward.ForwardWitness, W.check = true :=
  W9Certificate.Forward.no_accepted_forwardWitness

end Finite
end StrongTheorems
end SmollReemanian
