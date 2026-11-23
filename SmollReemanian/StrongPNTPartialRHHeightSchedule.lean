import RH_HilbertLimit.AnalyticClosure
import W9Certificate.Imported.AnchorHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discrete finite-height critical-line schedule

For a real cutoff `H`, `XiZerosCriticalThrough H` says that every literal
actual-xi zero with ordinate at most `H` lies on the critical line.  A sound
finite zero-isolation plus Turing-count certificate at height `H` is intended
to discharge this proposition.

The countable schedule at every natural height is exactly sufficient for the
existing literal native RH endpoint.  W9 supplies the initial cutoff through
height six unconditionally, because the first possible actual-xi zero has
absolute ordinate strictly greater than `13 / 2`.

This file defines semantic interfaces only.  It does not construct a raw zero
list, interval checker, Turing receipt, or all-height schedule.
Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- Partial RH for the literal actual xi function through one symmetric height. -/
def XiZerosCriticalThrough (H : ℝ) : Prop :=
  ∀ s : ℂ, AWPIRH.xi s = 0 → |s.im| ≤ H → s.re = 1 / 2

/-- Literal native RH supplies every finite-height certificate. -/
theorem xiZerosCriticalThrough_of_nativeRH
    (hRH : _root_.RiemannHypothesis) (H : ℝ) :
    XiZerosCriticalThrough H := by
  have hcrit := nativeRH_iff_xiZerosCritical.mp hRH
  intro s hs _hheight
  exact hcrit s hs

/-- The W9 height gap makes partial RH through height six vacuous. -/
theorem w9_xiZerosCriticalThrough_six :
    XiZerosCriticalThrough 6 := by
  intro s hs hheight
  have hgap := actual_xi_zero_thirteen_halves_lt_abs_im hs
  exfalso
  norm_num at hgap hheight
  linarith

/-- One finite-height critical-line certificate at every positive integer
height.  The individual certificates are intended to be finite Turing/interval
packets, but remain semantic here. -/
def DiscreteXiZerosCriticalSchedule : Prop :=
  ∀ k : ℕ, 0 < k → XiZerosCriticalThrough k

/-- The all-height schedule covers every actual xi zero and closes native RH. -/
theorem nativeRH_of_discreteXiZerosCriticalSchedule
    (h : DiscreteXiZerosCriticalSchedule) :
    _root_.RiemannHypothesis := by
  apply nativeRH_iff_xiZerosCritical.mpr
  intro s hs
  obtain ⟨k, hk⟩ := exists_nat_gt |s.im|
  have hkpos : 0 < k := by
    by_contra hnot
    have hkzero : k = 0 := Nat.eq_zero_of_not_pos hnot
    subst k
    norm_num at hk
    exact (not_lt_of_ge (abs_nonneg s.im)) hk
  exact h k hkpos s hs hk.le

/-- The countable finite-height schedule is an exact RH equivalence. -/
theorem discreteXiZerosCriticalSchedule_iff_nativeRH :
    DiscreteXiZerosCriticalSchedule ↔ _root_.RiemannHypothesis := by
  constructor
  · exact nativeRH_of_discreteXiZerosCriticalSchedule
  · intro hRH k _hk
    exact xiZerosCriticalThrough_of_nativeRH hRH k

end SmollReemanian
