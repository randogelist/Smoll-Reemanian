import SmollReemanian.StrongPNTPrimeDerivatives
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic zeta-pole removal using Mathlib's entire riemannZeta₁

Pinned Mathlib defines an entire factor riemannZeta₁ satisfying
  zeta(s) = (s-1)^(-1) * riemannZeta₁(s)
away from s=1, with riemannZeta₁(1)=1.

Consequently the prime-side expression
  L_Lambda(s) - 1/(s-1)
on Re(s)>1 agrees with -logDeriv riemannZeta₁(s), which is analytic at s=1.

This is a genuine pole-removal bridge, but it is not yet the completed-xi
identity, a quantitative center-moment enclosure, a Bernstein contraction,
or RH.

Only authorized source-matched external CI may compile and audit.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- The canonical analytic continuation of the pole-subtracted prime
logarithmic derivative near s=1. -/
def regularizedPrimeLogDerivative (s : ℂ) : ℂ :=
  - logDeriv riemannZeta₁ s

/-- Literal von-Mangoldt L-series equals minus the zeta logarithmic derivative
throughout its half-plane of convergence. -/
theorem actualVonMangoldt_LSeries_eq_neg_zetaLogDeriv
    {s : ℂ} (hs : 1 < s.re) :
    LSeries actualVonMangoldtComplex s =
      - logDeriv riemannZeta s := by
  change LSeries
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      - logDeriv riemannZeta s
  simpa only [logDeriv_apply, neg_div] using
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)

/-- Exact multiplicative pole separation of the zeta logarithmic derivative
on the convergent prime half-plane. -/
theorem zetaLogDeriv_eq_neg_inv_sub_add_zetaOne
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s =
      - (s - 1)⁻¹ + logDeriv riemannZeta₁ s := by
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs.le
  have hzeta1 : riemannZeta₁ s ≠ 0 := by
    intro hzero
    apply hzeta
    rw [riemannZeta_eq_inv_sub_mul hs1, hzero, mul_zero]
  rw [logDeriv_apply, logDeriv_apply,
    deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
    riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, hzeta1]

/-- On Re(s)>1, the finite-prime/L-series pole subtraction is exactly the
analytic regularized zeta logarithmic derivative. -/
theorem primePoleSubtraction_eq_regularized
    {s : ℂ} (hs : 1 < s.re) :
    LSeries actualVonMangoldtComplex s - 1 / (s - 1) =
      regularizedPrimeLogDerivative s := by
  rw [actualVonMangoldt_LSeries_eq_neg_zetaLogDeriv hs,
    zetaLogDeriv_eq_neg_inv_sub_add_zetaOne hs]
  simp only [regularizedPrimeLogDerivative, one_div]
  ring

/-- The regularized prime logarithmic derivative is analytic across the
removed zeta pole. -/
theorem regularizedPrimeLogDerivative_analyticAt_one :
    AnalyticAt ℂ regularizedPrimeLogDerivative (1 : ℂ) := by
  have hzeta1 :
      AnalyticAt ℂ riemannZeta₁ (1 : ℂ) := by
    have hglobal : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
    exact hglobal (1 : ℂ) (by simp)
  have hquot :
      AnalyticAt ℂ
        (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s)
        (1 : ℂ) :=
    hzeta1.deriv.div hzeta1 (by simp)
  unfold regularizedPrimeLogDerivative
  change AnalyticAt ℂ
    (fun s : ℂ => -(deriv riemannZeta₁ s / riemannZeta₁ s)) (1 : ℂ)
  simpa only [Pi.neg_apply] using hquot.neg

/-- Exact value of the pole-removed prime logarithmic derivative at s=1. -/
theorem regularizedPrimeLogDerivative_one :
    regularizedPrimeLogDerivative (1 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) := by
  simp [regularizedPrimeLogDerivative, logDeriv_apply]

end SmollReemanian
