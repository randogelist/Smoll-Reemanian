import SmollReemanian.StrongPNTPrimeDerivatives
import W9Certificate.Imported.AnchorHeight
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pole-free xi factorization through Mathlib's entire riemannZeta₁

Pinned Mathlib defines riemannZeta₁ so that the zeta pole at s=1 is
already removed.  On the open right half-plane the actual xi factors as
  xi(s) = (s/2) * Gamma_R(s) * riemannZeta₁(s),
including s=1 by the regularized values.

The W9 low-height theorem then gives a zero-free strip for riemannZeta₁
covering the real path between 1/2 and 3/2.  This is an unconditional
analytic support statement; it is not a Bernstein contraction or RH.

Only authorized source-matched external CI may compile and audit.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- Exact zeta-pole-free factorization of the literal actual xi on Re(s)>0. -/
theorem xi_eq_s_div_two_mul_gammaR_mul_zetaOne_of_re_pos
    {s : ℂ} (hs : 0 < s.re) :
    AWPIRH.xi s =
      (s / 2) * Complex.Gammaℝ s * riemannZeta₁ s := by
  by_cases h1 : s = 1
  · subst s
    norm_num [AWPIRH.xi]
  · have h0 : s ≠ 0 := by
      intro h
      subst s
      norm_num at hs
    have hGamma : Complex.Gammaℝ s ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos hs
    have hcompleted :
        completedRiemannZeta s =
          riemannZeta s * Complex.Gammaℝ s := by
      rw [riemannZeta_def_of_ne_zero h0]
      exact (div_mul_cancel₀ _ hGamma).symm
    rw [AWPIRH.xi_eq_completed h0 h1, hcompleted,
      riemannZeta_eq_inv_sub_mul h1]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp [hsub]
    ring

/-- W9 forces the entire pole-removed zeta factor to be nonzero in the
low-height right-half-plane strip. -/
theorem riemannZetaOne_ne_zero_of_re_pos_of_abs_im_le
    {s : ℂ} (hre : 0 < s.re)
    (him : |s.im| ≤ (13 / 2 : ℝ)) :
    riemannZeta₁ s ≠ 0 := by
  intro hzeta1
  have hfactor :=
    xi_eq_s_div_two_mul_gammaR_mul_zetaOne_of_re_pos hre
  have hxi : AWPIRH.xi s = 0 := by
    rw [hfactor, hzeta1, mul_zero]
  have hheight :=
    AngularMaster.actual_xi_zero_thirteen_halves_lt_abs_im hxi
  exact (not_lt_of_ge him) hheight

end SmollReemanian
