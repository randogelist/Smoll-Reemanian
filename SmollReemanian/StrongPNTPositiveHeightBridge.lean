import SmollReemanian.StrongPNTPartialRHHeightSchedule
import Mathlib.Tactic.Linarith

/-!
# Positive-height zero verification to symmetric xi partial RH

Finite zeta-zero computations are normally stated only for positive ordinates.
The actual moving-height W9 interface is symmetric in `|Im s|`.  Xi reflection
transfers a positive-height critical-line certificate to negative heights, and
the unconditional W9 height gap excludes ordinate zero.

No positive-height certificate is constructed here.  Only source-matched
external CI may compile and audit this source.  Local Lean, Lake, native
compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- The form produced by a positive-ordinate Turing/interval computation. -/
def PositiveXiZerosCriticalThrough (H : ℝ) : Prop :=
  ∀ s : ℂ, AWPIRH.xi s = 0 → 0 < s.im → s.im ≤ H → s.re = 1 / 2

/-- Positive-height critical-line verification gives the symmetric partial-RH
interface used by the moving W9 cone. -/
theorem xiZerosCriticalThrough_of_positive
    {H : ℝ} (hpositive : PositiveXiZerosCriticalThrough H) :
    XiZerosCriticalThrough H := by
  intro s hs hheight
  by_cases hpos : 0 < s.im
  · exact hpositive s hs hpos ((le_abs_self s.im).trans hheight)
  · by_cases hzero : s.im = 0
    · have hgap := actual_xi_zero_thirteen_halves_lt_abs_im hs
      rw [hzero, abs_zero] at hgap
      linarith
    · have hneg : s.im < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hzero
      let t : ℂ := 1 - s
      have htzero : AWPIRH.xi t = 0 := by
        dsimp [t]
        rw [AWPIRH.xi_reflection]
        exact hs
      have htim : 0 < t.im := by
        dsimp [t]
        simp only [Complex.sub_im, Complex.one_im, zero_sub]
        linarith
      have htle : t.im ≤ H := by
        have habs : |s.im| = -s.im := abs_of_neg hneg
        dsimp [t]
        simp only [Complex.sub_im, Complex.one_im, zero_sub]
        rw [← habs]
        exact hheight
      have htcrit := hpositive t htzero htim htle
      dsimp [t] at htcrit
      simp only [Complex.sub_re, Complex.one_re] at htcrit
      linarith

/-- Positive-ordinate form stated directly for the literal Mathlib zeta
function, matching rigorous numerical zero-verification theorems. -/
def PositiveZetaZerosCriticalThrough (H : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → s.im ≤ H → s.re = 1 / 2

/-- A positive-height zeta theorem transfers to the actual xi function. -/
theorem positiveXiZerosCriticalThrough_of_zeta
    {H : ℝ} (hzeta : PositiveZetaZerosCriticalThrough H) :
    PositiveXiZerosCriticalThrough H := by
  intro s hs hpos hheight
  have hnt := (xi_zero_iff_nontrivialZero s).mp hs
  exact hzeta s hnt.1 hpos hheight

/-- A positive-height zeta theorem therefore gives the symmetric xi receipt. -/
theorem xiZerosCriticalThrough_of_positiveZeta
    {H : ℝ} (hzeta : PositiveZetaZerosCriticalThrough H) :
    XiZerosCriticalThrough H :=
  xiZerosCriticalThrough_of_positive
    (positiveXiZerosCriticalThrough_of_zeta hzeta)

/-- A positive-height schedule at every positive integer is another exact
finite-computation interface for native RH. -/
def DiscretePositiveXiCriticalSchedule : Prop :=
  ∀ k : ℕ, 0 < k → PositiveXiZerosCriticalThrough k

theorem nativeRH_of_discretePositiveXiCriticalSchedule
    (h : DiscretePositiveXiCriticalSchedule) :
    _root_.RiemannHypothesis := by
  apply nativeRH_of_discreteXiZerosCriticalSchedule
  intro k hk
  exact xiZerosCriticalThrough_of_positive (h k hk)

end SmollReemanian
