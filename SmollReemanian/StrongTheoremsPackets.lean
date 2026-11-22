import SmollReemanian.StrongPNTRationalDiscreteSchedule

/-!
# Stable rational packet and cofinal-transport theorem batch

This facade groups the proof-free finite arithmetic checks and their semantic
soundness handoffs.  Boolean packet acceptance never supplies actual-node,
nominal-row, or cofinal soundness by itself; those obligations remain explicit.

Only source-matched external CI may compile and audit these declarations.
Local Lean and Lake execution remain forbidden.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian
namespace StrongTheorems
namespace Packets

open RH_HilbertLimit

/-- A successful finite row check proves its literal rational comparison. -/
theorem rowPacketCheckArithmetic
    (C : RationalRowPacket) (hcheck : C.check = true) :
    C.rowUpper + C.tail ≤ C.target :=
  C.check_arithmetic hcheck

/-- Independent nominal soundness transfers the finite rational boxes to the
finite-prefix row variation. -/
theorem rowPacketNominalVariation
    (C : RationalRowPacket) (s : Finset ActualPairIndex)
    (hbox : C.NominalSound s) :
    rowVariation (coneMomentEnclosure s).approximation C.degree ≤
      (C.rowUpper : ℝ) :=
  C.nominalVariation_le_rowUpper s hbox

/-- A row packet bounds the literal actual variation only under all displayed
spectral, nominal, and tail soundness premises. -/
theorem rowPacketVariation
    (C : RationalRowPacket)
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (hnominal : C.NominalSound s)
    (htail :
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ C.degree ≤
          (C.tail : ℝ))
    (hcheck : C.check = true) :
    actualVariation C.degree ≤ (C.target : ℝ) :=
  C.actualVariation_le_target_of_check
    s lower hlower hnominal htail hcheck

/-- A cofinal family of separately sound rational row packets closes literal
native RH. -/
theorem cofinalRowPacketsGiveRH
    (h : CofinalSoundRationalRowPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_cofinalSoundRationalRowPackets h

/-- A successful combined mass packet exposes its finite rational tail
inequality. -/
theorem massPacketCheckNumeric
    (C : RationalMassPacket) (hcheck : C.check = true) :
    0 ≤ C.massRadius ∧
      C.massRadius *
        (1 + 2 * C.massRadius) ^ C.base.degree ≤
          C.base.tail :=
  C.check_numeric hcheck

/-- A certified finite lower mass transfers the checked rational radius to the
true geometric spectral tail. -/
theorem massPacketTrueTail
    (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hcheck : C.check = true) :
    coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
        (C.base.tail : ℝ) :=
  C.true_geometric_tail_le_checked s hMass hcheck

/-- A checked mass packet bounds the literal actual variation under exactly
the two independent semantic soundness premises. -/
theorem massPacketVariation
    (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.check = true) :
    actualVariation C.base.degree ≤ (C.base.target : ℝ) :=
  C.actualVariation_le_target_of_check s hMass hNominal hcheck

/-- An integer precision level can be chosen beyond both an arbitrary degree
cutoff and a positive real error tolerance. -/
theorem discretePrecisionIndex
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ n ≤ k ∧ (1 : ℝ) / k ≤ ε :=
  exists_discrete_precision_index n ε hε

/-- Sound packets at every positive integer precision level give the semantic
cofinal near-one variation property. -/
theorem discretePacketsGiveCofinalVariation
    (h : DiscreteSoundRationalMassPackets) :
    CofinalNearOne actualVariation :=
  cofinal_actualVariation_of_discreteSoundRationalMassPackets h

/-- The same sound discrete packet schedule closes literal native RH. -/
theorem discretePacketsGiveRH
    (h : DiscreteSoundRationalMassPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteSoundRationalMassPackets h

end Packets
end StrongTheorems
end SmollReemanian
