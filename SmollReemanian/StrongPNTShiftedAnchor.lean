import SmollReemanian.StrongPNTWindowHarness
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shift the actual theta logarithmic derivative to the prime half-plane

The literal moment generating function is the logarithmic derivative of the
actual theta function at `z = 0`.  Its value at `z = 1` lies over `s = 3/2`,
where the von-Mangoldt Dirichlet series converges absolutely.  This file records
that exact first anchor.  Higher derivatives and the Taylor/Cauchy remainder
needed for a full moment enclosure remain separate obligations.

No local Lean or Lake execution was performed.  External CI is the only
compiler and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- The centered actual xi has the expected derivative at the shifted point
`w = 1`, corresponding to `s = 3/2`. -/
theorem centeredXi_hasDerivAt_one :
    HasDerivAt AWPIRH.centeredXi
      (deriv AWPIRH.xi (3 / 2 : ℂ)) (1 : ℂ) := by
  have hinner :
      HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) + w) 1 (1 : ℂ) := by
    simpa using ((hasDerivAt_id (1 : ℂ)).const_add (1 / 2 : ℂ))
  have houter :
      HasDerivAt AWPIRH.xi (deriv AWPIRH.xi (3 / 2 : ℂ))
        (3 / 2 : ℂ) :=
    (AWPIRH.xi_differentiable (3 / 2 : ℂ)).hasDerivAt
  have hpoint : (1 / 2 : ℂ) + 1 = 3 / 2 := by ring
  have houter' :
      HasDerivAt AWPIRH.xi (deriv AWPIRH.xi (3 / 2 : ℂ))
        ((1 / 2 : ℂ) + 1) := by
    rw [hpoint]
    exact houter
  have hcomp := houter'.comp (1 : ℂ) hinner
  change HasDerivAt
    (fun w : ℂ => AWPIRH.xi ((1 / 2 : ℂ) + w))
    (deriv AWPIRH.xi (3 / 2 : ℂ)) (1 : ℂ)
  change HasDerivAt
    (fun w : ℂ => AWPIRH.xi ((1 / 2 : ℂ) + w))
    (deriv AWPIRH.xi (3 / 2 : ℂ)) (1 : ℂ) at hcomp
  exact hcomp

/-- The principal complex square root has derivative `1/2` at one. -/
theorem complexSqrt_hasDerivAt_one :
    HasDerivAt Complex.sqrt (1 / 2 : ℂ) (1 : ℂ) := by
  have hslit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  simpa using Complex.hasDerivAt_sqrt hslit

/-- The first shifted theta derivative is half the xi derivative at `3/2`. -/
theorem theta_hasDerivAt_one :
    HasDerivAt AWPIRH.theta
      (deriv AWPIRH.xi (3 / 2 : ℂ) / 2) (1 : ℂ) := by
  have houter :
      HasDerivAt AWPIRH.centeredXi
        (deriv AWPIRH.xi (3 / 2 : ℂ)) (Complex.sqrt (1 : ℂ)) := by
    simpa using centeredXi_hasDerivAt_one
  have hcomp := houter.comp (1 : ℂ) complexSqrt_hasDerivAt_one
  have hcomp' :
      HasDerivAt
        (fun z : ℂ => AWPIRH.centeredXi (Complex.sqrt z))
        (deriv AWPIRH.xi (3 / 2 : ℂ) / 2) (1 : ℂ) := by
    change HasDerivAt
      (fun z : ℂ => AWPIRH.centeredXi (Complex.sqrt z))
      (deriv AWPIRH.xi (3 / 2 : ℂ) * (1 / 2 : ℂ)) (1 : ℂ) at hcomp
    simpa only [div_eq_mul_inv] using hcomp
  change HasDerivAt
    (fun z : ℂ => AWPIRH.centeredXi (Complex.sqrt z))
    (deriv AWPIRH.xi (3 / 2 : ℂ) / 2) (1 : ℂ)
  exact hcomp'

/-- Exact shifted-anchor identity for the literal actual logarithmic derivative. -/
theorem actualLogDerivative_one_eq_xiLogDerivative :
    actualLogDerivative 1 =
      deriv AWPIRH.xi (3 / 2 : ℂ) /
        (2 * AWPIRH.xi (3 / 2 : ℂ)) := by
  unfold actualLogDerivative
  rw [theta_hasDerivAt_one.deriv, AWPIRH.theta_one]
  ring

/-- The prime contribution at the shifted anchor is the literal von-Mangoldt
Dirichlet series.  This is already a Mathlib theorem on `re s > 1`. -/
theorem vonMangoldt_logDerivative_threeHalves :
    -deriv riemannZeta (3 / 2 : ℂ) / riemannZeta (3 / 2 : ℂ) =
      ∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / (n : ℂ) ^ (3 / 2 : ℂ) := by
  have hs : 1 < ((3 / 2 : ℂ).re) := by norm_num
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at hsum
    convert! hsum
    rename_i n
    by_cases h : n = 0 <;> simp [LSeries.term, h]

end SmollReemanian
