import SmollReemanian.StrongPNTDiscreteOnLineMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimal rational packet for the all-k on-line mass route

A packet contains only one rational lower bound for finite on-line canonical
mass.  At precision `k`, its Boolean checker verifies

    0 <= massLower <= 1
    k - 1 <= k * massLower.

For positive `k`, the last comparison is exactly
`1 - 1 / k <= massLower`.  The cross-multiplied checker avoids any division in
its finite arithmetic payload.

The checker contains no node, function, proposition, proof field, RH premise,
or infinite schedule.  Its soundness theorem separately requires a finite set
of actual canonical indices, proof that every listed node is on-line, and proof
that the packet's rational number is below their exact real mass.

One sound accepted packet at every positive integer precision supplies the
existing W9 cofinal on-line mass criterion and hence literal native RH.  This
file does not construct those packets or their actual-data receipts.

Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- One rational lower bound; the precision is supplied to the checker. -/
structure RationalOnLineMassPacket where
  massLower : ℚ
  deriving DecidableEq, Repr

namespace RationalOnLineMassPacket

/-- Terminating division-free rational arithmetic only. -/
def checkAt (C : RationalOnLineMassPacket) (k : ℕ) : Bool :=
  decide
    (0 < k ∧
      0 ≤ C.massLower ∧
      C.massLower ≤ 1 ∧
      (k : ℚ) - 1 ≤ (k : ℚ) * C.massLower)

/-- Extract the exact rational inequalities checked at one precision. -/
theorem checkAt_numeric
    (C : RationalOnLineMassPacket) (k : ℕ)
    (hcheck : C.checkAt k = true) :
    0 < k ∧
      0 ≤ C.massLower ∧
      C.massLower ≤ 1 ∧
      (k : ℚ) - 1 ≤ (k : ℚ) * C.massLower := by
  exact of_decide_eq_true hcheck

/-- Visible semantic receipt tying the single rational number to actual
canonical nodes. -/
def Sound
    (C : RationalOnLineMassPacket) (s : Finset ActualPairIndex) : Prop :=
  (∀ i ∈ s, (canonicalNode i).im = 0) ∧
    (C.massLower : ℝ) ≤ ∑ i ∈ s, (canonicalNode i).re

/-- A checked packet and its actual-data receipt give the required discrete
mass target. -/
theorem target_of_check
    (C : RationalOnLineMassPacket) (k : ℕ)
    (s : Finset ActualPairIndex)
    (hcheck : C.checkAt k = true)
    (hsound : C.Sound s) :
    (∀ i ∈ s, (canonicalNode i).im = 0) ∧
      1 - (1 : ℝ) / k ≤ ∑ i ∈ s, (canonicalNode i).re := by
  have hnum := C.checkAt_numeric k hcheck
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hnum.1
  have hscaled :
      (k : ℝ) - 1 ≤ (k : ℝ) * (C.massLower : ℝ) := by
    have hcast :
        (((((k : ℚ) - 1) : ℚ) : ℝ)) ≤
          (((((k : ℚ) * C.massLower) : ℚ) : ℝ)) :=
      (Rat.cast_le (K := ℝ)).2 hnum.2.2.2
    simpa using hcast
  have hleft :
      1 - (1 : ℝ) / (k : ℝ) =
        ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp [ne_of_gt hkR]
  have htarget :
      1 - (1 : ℝ) / (k : ℝ) ≤ (C.massLower : ℝ) := by
    rw [hleft]
    apply (div_le_iff₀ hkR).2
    simpa only [mul_comm] using hscaled
  exact ⟨hsound.1, htarget.trans hsound.2⟩

end RationalOnLineMassPacket

/-- One sound accepted one-number packet at every positive integer precision. -/
def DiscreteSoundRationalOnLineMassPackets : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ (C : RationalOnLineMassPacket) (s : Finset ActualPairIndex),
      C.checkAt k = true ∧ C.Sound s

/-- The proof-free all-k packet family gives the discrete W9 mass schedule. -/
theorem discreteCofinalOnLineMass_of_rationalPackets
    (h : DiscreteSoundRationalOnLineMassPackets) :
    DiscreteCofinalOnLineCanonicalMass := by
  intro k hk
  obtain ⟨C, s, hcheck, hsound⟩ := h k hk
  exact ⟨s, C.target_of_check k s hcheck hsound⟩

/-- One sound one-number packet at every positive precision closes literal
native RH through the W9 positive-mass saturation theorem. -/
theorem nativeRH_of_discreteSoundRationalOnLineMassPackets
    (h : DiscreteSoundRationalOnLineMassPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteCofinalOnLineCanonicalMass
    (discreteCofinalOnLineMass_of_rationalPackets h)

end SmollReemanian
