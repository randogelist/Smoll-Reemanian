import SmollReemanian.StrongPNTPrimeDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Pole-subtracted prime logarithmic derivative at the shifted anchor

The von-Mangoldt L-series is -zeta'/zeta on Re(s)>1 and inherits the
simple pole at s=1.  This module subtracts that principal part before
any attempt to transport prime-side derivatives toward the critical
center.

The all-order formulas below are exact at s=3/2.  They do not prove
analytic continuation of the pole-subtracted function across s=1,
do not identify it with the completed-xi logarithmic derivative, and
do not imply a Bernstein contraction or RH.

Only authorized source-matched external CI may compile and audit.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- Prime logarithmic derivative with the zeta pole principal part removed. -/
def poleSubtractedPrimeLogDerivative (s : ℂ) : ℂ :=
  LSeries actualVonMangoldtComplex s - 1 / (s - 1)

/-- Exact all-order derivatives of the principal part at s=3/2. -/
theorem iteratedDeriv_one_div_sub_one_threeHalves (k : ℕ) :
    iteratedDeriv k (fun s : ℂ => 1 / (s - 1)) (3 / 2 : ℂ) =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        ((1 / 2 : ℂ) ^ (-1 - (k : ℤ))) := by
  rw [iteratedDeriv_comp_sub_const
    (n := k) (f := fun y : ℂ => 1 / y) (s := (1 : ℂ))]
  have h := iteratedDerivWithin_one_div
    (𝕜 := ℂ) (s := Set.univ) k isOpen_univ
  have hx := h (by simp : (1 / 2 : ℂ) ∈ Set.univ)
  simp only [iteratedDerivWithin_univ] at hx
  convert hx using 1 <;> norm_num

/-- Exact all-order derivatives of the pole-subtracted prime object at 3/2.
The right-hand side is the logarithmically weighted von-Mangoldt L-series
minus the explicit derivative of the principal part. -/
theorem poleSubtractedPrimeLogDerivative_iteratedDeriv_threeHalves (k : ℕ) :
    iteratedDeriv k poleSubtractedPrimeLogDerivative (3 / 2 : ℂ) =
      (-1 : ℂ) ^ k *
          LSeries ((LSeries.logMul^[k]) actualVonMangoldtComplex)
            (3 / 2 : ℂ) -
        ((-1 : ℂ) ^ k * (k.factorial : ℂ) *
          ((1 / 2 : ℂ) ^ (-1 - (k : ℤ)))) := by
  have hLanalytic :
      AnalyticAt ℂ (LSeries actualVonMangoldtComplex) (3 / 2 : ℂ) :=
    (LSeries_analyticOnNhd actualVonMangoldtComplex)
      (3 / 2 : ℂ) actualVonMangoldt_abscissa_lt_threeHalves
  have hL : ContDiffAt ℂ k (LSeries actualVonMangoldtComplex) (3 / 2 : ℂ) :=
    hLanalytic.contDiffAt
  have hrec :
      ContDiffAt ℂ k (fun s : ℂ => 1 / (s - 1)) (3 / 2 : ℂ) := by
    fun_prop (disch := norm_num)
  unfold poleSubtractedPrimeLogDerivative
  change iteratedDeriv k
    ((LSeries actualVonMangoldtComplex) - (fun s : ℂ => 1 / (s - 1)))
    (3 / 2 : ℂ) = _
  rw [iteratedDeriv_sub hL hrec,
    actualVonMangoldt_LSeries_iteratedDeriv_threeHalves,
    iteratedDeriv_one_div_sub_one_threeHalves]

/-- The zeroth-order pole subtraction at the shifted prime anchor. -/
theorem poleSubtractedPrimeLogDerivative_threeHalves :
    poleSubtractedPrimeLogDerivative (3 / 2 : ℂ) =
      LSeries actualVonMangoldtComplex (3 / 2 : ℂ) - 2 := by
  norm_num [poleSubtractedPrimeLogDerivative]

end SmollReemanian
