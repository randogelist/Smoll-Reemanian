import RH_HilbertLimit.Bernstein
import Mathlib.Tactic.Linarith

/-!
# Two-valuation cone obstruction — lead-support foundation

This is the elementary arithmetic contradiction needed by a future proof
that the present native ForwardWitness certificate grammar has no accepted
packet. It does NOT itself prove rejection of every ForwardWitness.
Prepared for external-only Lean verification; never tested locally.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- If changing a formal atom makes the target decrease by one, but makes
    an allowed nonnegative-premise cone increase, the two checked identities
    are incompatible. A separate soundness theorem is still required to
    extract these identities from the actual ForwardWitness checker. -/
theorem NEXT_DEFECT_TWO_VALUATION_CONE_OBSTRUCTION
    (s : Finset ℕ) (coeff : ℕ → ℝ)
    (hcoeff : ∀ i ∈ s, 0 ≤ coeff i)
    (targetBase premiseBase : ℝ)
    (hzero : targetBase = premiseBase)
    (hone : targetBase - 1 = premiseBase + ∑ i ∈ s, coeff i) :
    False := by
  have hsum : 0 ≤ ∑ i ∈ s, coeff i :=
    Finset.sum_nonneg hcoeff
  linarith

end SmollReemanian
