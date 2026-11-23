import SmollReemanian.StrongPNTFiniteHeightRateSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimal rational packet for finite-height W9 rates

A raw packet stores only one rational height.  At precision `k`, its Boolean
checker verifies

    0 < k,
    1 <= height,
    2 * k <= 4 * height^2 - 1.

The separate semantic receipt says that every literal xi zero through that
height lies on the critical line.  The moving W9 cone then converts the packet
to spectral rate `1 + 1 / k`.  One sound packet at every positive integer
precision closes literal native RH.

No zero list, Turing count, interval proof, or all-k packet family is
constructed here.  Only source-matched external CI may compile and audit this
source.  Local Lean, Lake, native compiler execution, and local kernel audits
are forbidden.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

structure RationalFiniteHeightRatePacket where
  height : ℚ
  deriving DecidableEq, Repr

namespace RationalFiniteHeightRatePacket

/-- Terminating rational arithmetic only. -/
def checkAt (C : RationalFiniteHeightRatePacket) (k : ℕ) : Bool :=
  decide
    (0 < k ∧
      1 ≤ C.height ∧
      (2 : ℚ) * k ≤ 4 * C.height ^ 2 - 1)

/-- The one semantic receipt that a future zero-isolation and Turing checker
must supply. -/
def Sound (C : RationalFiniteHeightRatePacket) : Prop :=
  XiZerosCriticalThrough (C.height : ℝ)

/-- Extract the literal checked rational inequalities. -/
theorem checkAt_numeric
    (C : RationalFiniteHeightRatePacket) (k : ℕ)
    (hcheck : C.checkAt k = true) :
    0 < k ∧
      1 ≤ C.height ∧
      (2 : ℚ) * k ≤ 4 * C.height ^ 2 - 1 := by
  exact of_decide_eq_true hcheck

/-- A checked rational height and its actual-xi receipt give the semantic
finite-height rate certificate. -/
theorem finiteHeightRateCertificate_of_check
    (C : RationalFiniteHeightRatePacket) (k : ℕ)
    (hcheck : C.checkAt k = true) (hsound : C.Sound) :
    FiniteHeightRateCertificate k := by
  have hnum := C.checkAt_numeric k hcheck
  refine ⟨(C.height : ℝ), ?_, ?_, hsound⟩
  · exact (Rat.cast_le (K := ℝ)).2 hnum.2.1
  · have hcast :
        (((((2 : ℚ) * k) : ℚ) : ℝ)) ≤
          (((((4 : ℚ) * C.height ^ 2 - 1) : ℚ) : ℝ)) :=
      (Rat.cast_le (K := ℝ)).2 hnum.2.2
    simpa using hcast

end RationalFiniteHeightRatePacket

/-- One sound accepted finite-height packet at every positive rate level. -/
def DiscreteSoundRationalFiniteHeightRatePackets : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ C : RationalFiniteHeightRatePacket,
      C.checkAt k = true ∧ C.Sound

/-- The proof-free all-k rational-height schedule supplies the semantic
finite-height schedule. -/
theorem discreteFiniteHeightRateCertificates_of_rationalPackets
    (h : DiscreteSoundRationalFiniteHeightRatePackets) :
    DiscreteFiniteHeightRateCertificates := by
  intro k hk
  obtain ⟨C, hcheck, hsound⟩ := h k hk
  exact C.finiteHeightRateCertificate_of_check k hcheck hsound

/-- One sound one-number finite-height packet at every positive precision
closes the literal native RH endpoint. -/
theorem nativeRH_of_discreteSoundRationalFiniteHeightRatePackets
    (h : DiscreteSoundRationalFiniteHeightRatePackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteFiniteHeightRateCertificates
    (discreteFiniteHeightRateCertificates_of_rationalPackets h)

end SmollReemanian
