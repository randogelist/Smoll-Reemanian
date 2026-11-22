import SmollReemanian.StrongPNTXiLogDerivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Square-coordinate logarithmic derivative bridge

The actual theta function satisfies theta(w^2) = centeredXi(w).
Differentiating this global identity gives an exact bridge between the
centered-xi logarithmic derivative in the w-coordinate and the literal
theta logarithmic derivative in the z=w^2 coordinate used to define
the actual moments.

No nonvanishing premise is required because Mathlib division is totalized
and the identity is algebraic after differentiating.

This module does not yet extract the general odd-derivative coefficient
formula, give a finite Taylor remainder, prove a Bernstein contraction,
or establish RH.

Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- Exact global logarithmic-derivative square-coordinate identity. -/
theorem centeredXi_logDeriv_eq_two_mul_actualLogDerivative_square
    (w : ℂ) :
    logDeriv AWPIRH.centeredXi w =
      (2 : ℂ) * w * actualLogDerivative (w ^ 2) := by
  have htheta :
      HasDerivAt AWPIRH.theta
        (deriv AWPIRH.theta (w ^ 2)) (w ^ 2) :=
    (AWPIRH.theta_differentiable (w ^ 2)).hasDerivAt
  have hpow :
      HasDerivAt (fun u : ℂ => u ^ 2)
        ((2 : ℂ) * w) w := by
    simpa using hasDerivAt_pow 2 w
  have hcomp :=
    htheta.comp w hpow
  have hcenter :
      HasDerivAt AWPIRH.centeredXi
        (deriv AWPIRH.theta (w ^ 2) * ((2 : ℂ) * w)) w := by
    have hfun :
        (fun u : ℂ => AWPIRH.theta (u ^ 2)) =
          AWPIRH.centeredXi := by
      funext u
      exact AWPIRH.theta_square u
    rw [← hfun]
    simpa only [Function.comp_def] using hcomp
  rw [logDeriv_apply, hcenter.deriv]
  unfold actualLogDerivative
  rw [← AWPIRH.theta_square w]
  ring

/-- Function-level form of the same exact bridge. -/
theorem centeredXi_logDeriv_eq_two_mul_actualLogDerivative_square_fun :
    (fun w : ℂ => logDeriv AWPIRH.centeredXi w) =
      (fun w : ℂ => (2 : ℂ) * w * actualLogDerivative (w ^ 2)) := by
  funext w
  exact centeredXi_logDeriv_eq_two_mul_actualLogDerivative_square w

end SmollReemanian
