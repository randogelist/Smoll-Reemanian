import W9Certificate.Actual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Explicit inverse zero-scale bound from the W9 height gap

Every actual theta zero gives an actual xi zero after the principal-square-root
pullback.  The unconditional W9 height gap `|Im s| > 13/2` therefore forces
each squared pullback zero scale to have norm greater than `169/4`.  Its
inverse norm is consequently less than `4/169`.

This is a quantitative input for larger resolvent domains and explicit
Cauchy bounds.  It does not imply Bernstein contraction or RH.
Only source-matched external CI may compile and audit this source.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open AngularMaster RH_HilbertLimit

/-- Every literal squared pullback zero scale lies outside the radius `169/4`. -/
theorem actualComplexScale_norm_gt_169_div_4
    (i : ActualPairIndex) :
    (169 / 4 : ℝ) < ‖actualComplexScale i‖ := by
  have htheta : AWPIRH.theta (-actualComplexScale i) = 0 :=
    actual_theta_neg_complexScale_zero i
  have hxi :
      AWPIRH.xi
        ((1 / 2 : ℂ) + Complex.sqrt (-actualComplexScale i)) = 0 := by
    simpa [AWPIRH.theta, AWPIRH.centeredXi] using htheta
  have him := actual_xi_zero_thirteen_halves_lt_abs_im hxi
  have himsqrt :
      (13 / 2 : ℝ) <
        |(Complex.sqrt (-actualComplexScale i)).im| := by
    simpa using him
  have hsqrt :
      (13 / 2 : ℝ) < ‖Complex.sqrt (-actualComplexScale i)‖ :=
    himsqrt.trans_le (Complex.abs_im_le_norm _)
  have hsquare :
      (13 / 2 : ℝ) ^ 2 <
        ‖Complex.sqrt (-actualComplexScale i)‖ ^ 2 := by
    nlinarith [norm_nonneg (Complex.sqrt (-actualComplexScale i))]
  calc
    (169 / 4 : ℝ) = (13 / 2 : ℝ) ^ 2 := by norm_num
    _ < ‖Complex.sqrt (-actualComplexScale i)‖ ^ 2 := hsquare
    _ = ‖(Complex.sqrt (-actualComplexScale i)) ^ 2‖ := by
      rw [norm_pow]
    _ = ‖-actualComplexScale i‖ := by
      rw [AWPIRH.complex_sqrt_sq]
    _ = ‖actualComplexScale i‖ := norm_neg _

/-- Uniform inverse-scale norm bound obtained by inverting the W9 height gap. -/
theorem actualComplexScale_inv_norm_lt_4_div_169
    (i : ActualPairIndex) :
    ‖(actualComplexScale i)⁻¹‖ < (4 / 169 : ℝ) := by
  rw [norm_inv]
  have hscale := actualComplexScale_norm_gt_169_div_4 i
  have hleft : (0 : ℝ) < 169 / 4 := by norm_num
  have hright : 0 < ‖actualComplexScale i‖ :=
    hleft.trans hscale
  have hinv := (inv_lt_inv₀ hright hleft).2 hscale
  norm_num at hinv ⊢
  exact hinv

end SmollReemanian
