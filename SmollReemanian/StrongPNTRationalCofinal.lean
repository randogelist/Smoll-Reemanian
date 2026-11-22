import SmollReemanian.StrongPNTRationalMassPacket

/-!
# Cofinal family of sound proof-free rational mass/row packets

The finite raw RationalMassPacket checker uses only integer array
lengths, rational absolute values, finite sums and powers, and rational
comparisons. Its certified soundness theorem retains the actual-node
mass and nominal Bernstein-box semantics as EXPLICIT premises.

This module wraps a cofinal collection of such independently sound
finite packets into the already verified HVR monotone-variation
criterion. The all-order cofinal generator is a semantic hypothesis,
NOT a constructed algorithm or a globally accepted RH witness.

A closed degree-zero smoke packet below verifies that the raw Boolean
is genuinely reducible with Lean's decide tactic. It is only a finite
arithmetic exercise and not a global RH candidate.

No local Lean/Lake execution or local kernel audits; CI only.
-/

set_option autoImplicit false

namespace SmollReemanian

open RH_HilbertLimit

noncomputable section

/-- Explicitly separated cofinal soundness obligation. The raw packet
has no proof fields; actual spectral node information is verified
outside the Boolean checker for each finite input. -/
def CofinalSoundRationalMassPackets : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (C : RationalMassPacket) (s : Finset ActualPairIndex),
      n ≤ C.base.degree ∧
      C.check = true ∧
      (C.massLower : ℝ) ≤ (∑ i ∈ s, (canonicalNode i).re) ∧
      C.base.NominalSound s ∧
      (C.base.target : ℝ) ≤ 1 + ε

/-- A uniformly justified family of terminating rational checks
at arbitrarily large degrees would prove literal Mathlib RH. The
actual existence/generation of that family is not shown here. -/
theorem nativeRH_of_cofinalSoundRationalMassPackets
    (h : CofinalSoundRationalMassPackets) :
    _root_.RiemannHypothesis := by
  apply nativeRH_of_cofinal_actualVariation_near_one
  intro n ε hε
  obtain ⟨C, s, hN, hcheck, hMass, hNominal, htarget⟩ :=
    h n ε hε
  exact ⟨C.base.degree, hN,
    (C.actualVariation_le_target_of_check s hMass
      hNominal hcheck).trans htarget⟩

end

/-- Closed, trivial degree-zero arithmetic smoke packet. This does
NOT purport to be a global or post-W9 witness. -/
def arithmeticZeroPacket : RationalMassPacket where
  base :=
    { degree := 0
      nominal := #[0]
      radius := #[0]
      tail := 2
      target := 2 }
  massLower := 0

/-- Force native finite rational evaluation, not a nonterminating
semantic checker. No RH claim follows from this finite result. -/
theorem arithmeticZeroPacket_check :
    arithmeticZeroPacket.check = true := by
  norm_num [arithmeticZeroPacket,
    RationalMassPacket.check, RationalMassPacket.massRadius,
    RationalRowPacket.check, RationalRowPacket.rowUpper,
    Finset.sum_range_succ]

end SmollReemanian
