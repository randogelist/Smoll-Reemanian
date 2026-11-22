import W9Certificate.Forward.StrictChecker

/-!
# Native witness caller

This module exposes the existing raw finite checker's exact forward theorem.
The accepted proof is separate from the raw packet. No accepted global packet
is constructed here. The positive-realization route is in PositiveRealization.
-/

set_option autoImplicit false

namespace SmollReemanian

open W9Certificate.Forward

/-- Admission evidence for an unchanged raw finite packet.
This wrapper contains a proof; it is not itself a raw arithmetic certificate. -/
structure CheckedWitness where
  packet : ForwardWitness
  accepted : packet.check = true

/-- An admitted packet reaches the literal Mathlib RH proposition. -/
theorem CheckedWitness.nativeRH (w : CheckedWitness) :
    _root_.RiemannHypothesis :=
  w.packet.nativeRH_of_check w.accepted

/-- Direct caller for a raw packet and its independently supplied acceptance proof. -/
theorem nativeRH_of_checkedWitness (w : ForwardWitness)
    (accepted : w.check = true) : _root_.RiemannHypothesis :=
  w.nativeRH_of_check accepted

/-- The actual flux interface remains available independently of the legacy grammar. -/
theorem nativeRH_of_actualFlux (K : ℕ) (H : ℕ → ℕ → ℝ)
    (anchor : ∀ j, H 8 j = 0)
    (step : FluxStepFromEight K H) : _root_.RiemannHypothesis :=
  nativeRH_of_anchor_and_step K H anchor step

/-- The accepted finite W9 seed is retained with its original checker. -/
theorem finiteSeedAccepted :
    W9Certificate.check W9Certificate.w9 = true :=
  W9Certificate.w9_accepted

/-- The finite seed is not silently promoted to a global packet. -/
theorem legacyZeroPacketRejected :
    ForwardWitness.rejectedZeroWitness.check = false :=
  ForwardWitness.rejectedZeroWitness_check

end SmollReemanian
