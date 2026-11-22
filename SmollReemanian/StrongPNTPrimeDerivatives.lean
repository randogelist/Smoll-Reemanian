import SmollReemanian.StrongPNTDiscreteTail
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.NormNum

/-!
# Higher derivatives of the literal von-Mangoldt L-series at 3/2

The prime-side anchor s=3/2 is within the half-plane of absolute
convergence of the von-Mangoldt Dirichlet series. Mathlib's already
proved all-order L-series derivative theorem supplies its derivatives
as log-weighted L-series. There is no added PNT or RH hypothesis.

This is NOT a theorem about the actual xi logarithmic derivative:
completed-zeta gamma terms and the theta coordinate change still need
an explicit, audited bridge. The strong-PNT tail source is separate.
External source-matched Lean CI is the only authorized verifier.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- Actual von-Mangoldt arithmetic coefficients embedded into ℂ. -/
def actualVonMangoldtComplex (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ)

/-- An explicit left margin inside the Dirichlet convergence half-plane. -/
theorem actualVonMangoldt_abscissa_lt_threeHalves :
    LSeries.abscissaOfAbsConv actualVonMangoldtComplex <
      ((3 / 2 : ℂ).re) := by
  have hsum : LSeriesSummable actualVonMangoldtComplex (5 / 4 : ℂ) := by
    change LSeriesSummable
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      (5 / 4 : ℂ)
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (5 / 4 : ℂ)) (by norm_num)
  have hbound :
      LSeries.abscissaOfAbsConv actualVonMangoldtComplex ≤
        ((5 / 4 : ℂ).re) := hsum.abscissaOfAbsConv_le
  have hstrict : ((5 / 4 : ℂ).re) < ((3 / 2 : ℂ).re) := by norm_num
  exact hbound.trans_lt (EReal.coe_lt_coe_iff.mpr hstrict)

/-- All derivative orders at the exact prime-side center, with no analytic
remainder or prime-tail assumption hidden in the theorem. -/
theorem actualVonMangoldt_LSeries_iteratedDeriv_threeHalves (k : ℕ) :
    iteratedDeriv k (LSeries actualVonMangoldtComplex) (3 / 2 : ℂ) =
      (-1 : ℂ) ^ k *
        LSeries ((LSeries.logMul^[k]) actualVonMangoldtComplex)
          (3 / 2 : ℂ) := by
  exact LSeries_iteratedDeriv k
    actualVonMangoldt_abscissa_lt_threeHalves

end SmollReemanian
