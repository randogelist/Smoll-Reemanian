import SmollReemanian.StrongPNTPoleSubtraction
import SmollReemanian.StrongPNTZetaOneContinuation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-!
# All-order derivatives of the pole-free prime continuation

The literal pole-subtracted von-Mangoldt L-series and Mathlib's entire
`riemannZeta₁` continuation agree on the open half-plane `re s > 1`.
Therefore their germs, and hence every iterated derivative, agree at
`s = 3/2`.  This converts the analytic continuation used by the completed-xi
bridge into explicit logarithmically weighted prime L-series derivatives.

No Taylor remainder, Bernstein contraction, packet schedule, or RH witness is
claimed.  Authorized source-matched external CI is the only verifier.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace SmollReemanian

/-- The literal prime pole subtraction and its entire zeta-one continuation
agree as germs at the shifted anchor. -/
theorem poleSubtractedPrime_eq_regularized_eventually_threeHalves :
    poleSubtractedPrimeLogDerivative =ᶠ[𝓝 (3 / 2 : ℂ)]
      regularizedPrimeLogDerivative := by
  have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 (3 / 2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with s hs
  exact primePoleSubtraction_eq_regularized hs

/-- Exact all-order derivatives of the pole-free prime continuation at `3/2`.
The right side is a logarithmically weighted von-Mangoldt L-series minus the
explicit derivative of the zeta pole principal part. -/
theorem regularizedPrimeLogDerivative_iteratedDeriv_threeHalves (k : ℕ) :
    iteratedDeriv k regularizedPrimeLogDerivative (3 / 2 : ℂ) =
      (-1 : ℂ) ^ k *
          LSeries ((LSeries.logMul^[k]) actualVonMangoldtComplex)
            (3 / 2 : ℂ) -
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) *
          ((1 / 2 : ℂ) ^ (-1 - (k : ℤ)))) := by
  rw [← poleSubtractedPrime_eq_regularized_eventually_threeHalves.iteratedDeriv_eq k]
  exact poleSubtractedPrimeLogDerivative_iteratedDeriv_threeHalves k

end SmollReemanian
