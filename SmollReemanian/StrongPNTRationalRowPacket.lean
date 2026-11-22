import SmollReemanian.StrongPNTGeometricCofinal
import SmollReemanian.StrongPNTMassGeometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof-free finite rational Bernstein-row packet

A raw packet stores a degree, finite arrays of rational nominal Bernstein
weights and radii, a rational tail budget and a rational target. Its
check is a terminating Boolean test of array lengths and a finite
rational inequality. It has NO mathematical function, proposition, or
proof fields.

The semantic soundness theorem receives, separately, actual-node lower
mass bounds, a true bound on each finite spectral row coefficient, and
a bound on the finite-mass geometric remainder. None of these are
claimed to follow from the raw Bool check.

The cofinal quantifier over sound packets is an explicit open input.
The packet alone does not establish RH.

External matched Lean CI is the sole compilation/axiom authority.
No local Lean, Lake, or local kernel audit.
-/

set_option autoImplicit false
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Only finite, first-order, computational data. No proofs or semantic
assertions occur in the packet. -/
structure RationalRowPacket where
  degree : ℕ
  nominal : Array ℚ
  radius : Array ℚ
  tail : ℚ
  target : ℚ

namespace RationalRowPacket

/-- Total nominal row variation enlarged by the certified component
radii; the default is only used if a malformed array is supplied,
which the checker rejects. -/
def rowUpper (C : RationalRowPacket) : ℚ :=
  ∑ j ∈ Finset.range (C.degree + 1),
    (|C.nominal.getD j 0| + C.radius.getD j 0)

/-- Finite rational checker: size matching and a single finite
rational comparison. No semantic theorem or noncomputable oracle is
called by this check. -/
def check (C : RationalRowPacket) : Bool :=
  decide (C.nominal.size = C.degree + 1 ∧
    C.radius.size = C.degree + 1 ∧
    C.rowUpper + C.tail ≤ C.target)

noncomputable section

/-- A successful finite checker proves its literal arithmetic
comparison, without asserting that the packet's numbers are true
enclosures of the actual xi moments. -/
theorem check_arithmetic (C : RationalRowPacket)
    (hcheck : C.check = true) :
    C.rowUpper + C.tail ≤ C.target := by
  have h :
      C.nominal.size = C.degree + 1 ∧
      C.radius.size = C.degree + 1 ∧
      C.rowUpper + C.tail ≤ C.target :=
    of_decide_eq_true hcheck
  exact h.2.2

/-- The semantic nominal-row validation: the finite rational radii
really enclose coefficients formed from the exact finite spectral
prefix. This premise MUST be justified independently by a zero
certificate, interval arithmetic, or another valid analytic theorem. -/
def NominalSound (C : RationalRowPacket)
    (s : Finset ActualPairIndex) : Prop :=
  ∀ j : ℕ, j ≤ C.degree →
    |bernsteinWeight (coneMomentEnclosure s).approximation C.degree j -
      (C.nominal.getD j 0 : ℝ)| ≤
      (C.radius.getD j 0 : ℝ)

/-- The nominal soundness premise transfers finite rational radii
to an actual row-variation upper bound for that finite prefix. -/
theorem nominalVariation_le_rowUpper
    (C : RationalRowPacket) (s : Finset ActualPairIndex)
    (hbox : C.NominalSound s) :
    rowVariation (coneMomentEnclosure s).approximation C.degree ≤
      (C.rowUpper : ℝ) := by
  have hrow :
      rowVariation (coneMomentEnclosure s).approximation C.degree ≤
        ∑ j ∈ Finset.range (C.degree + 1),
          (|(C.nominal.getD j 0 : ℝ)| + (C.radius.getD j 0 : ℝ)) := by
    unfold rowVariation
    apply Finset.sum_le_sum
    intro j hj
    have hjN : j ≤ C.degree := by
      have hjlt := Finset.mem_range.mp hj
      omega
    have hdiff := hbox j hjN
    calc
      |bernsteinWeight (coneMomentEnclosure s).approximation C.degree j| =
          |(bernsteinWeight (coneMomentEnclosure s).approximation C.degree j -
              (C.nominal.getD j 0 : ℝ)) +
              (C.nominal.getD j 0 : ℝ)| := by
                rw [sub_add_cancel]
      _ ≤ |bernsteinWeight (coneMomentEnclosure s).approximation C.degree j -
              (C.nominal.getD j 0 : ℝ)| +
              |(C.nominal.getD j 0 : ℝ)| := abs_add_le _ _
      _ ≤ |(C.nominal.getD j 0 : ℝ)| +
              (C.radius.getD j 0 : ℝ) := by linarith
  have hcast :
      (C.rowUpper : ℝ) =
        ∑ j ∈ Finset.range (C.degree + 1),
          (|(C.nominal.getD j 0 : ℝ)| + (C.radius.getD j 0 : ℝ)) := by
    unfold rowUpper
    norm_cast
  rw [hcast]
  exact hrow

/-- The *only* analytic inputs here are visible, independent premises:
actual-node mass bounds; nominal-row enclosures; and the certified
upper bound for the geometric tail. -/
theorem actualVariation_le_target_of_check
    (C : RationalRowPacket)
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (hnominal : C.NominalSound s)
    (htail :
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ C.degree ≤
          (C.tail : ℝ))
    (hcheck : C.check = true) :
    actualVariation C.degree ≤ (C.target : ℝ) := by
  have hnominalBound : rowVariation
      (coneMomentEnclosure s).approximation C.degree ≤
      (C.rowUpper : ℝ) :=
    C.nominalVariation_le_rowUpper s hnominal
  have hgeo : coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.degree ≤
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ C.degree :=
    coneGeometricRowError_le_finiteMassMajorant s lower hlower C.degree
  have hactual :=
    actualVariation_le_cone_nominal_plus_geometric s C.degree
  have hrat : (C.rowUpper : ℝ) + (C.tail : ℝ) ≤
      (C.target : ℝ) := by
    exact_mod_cast C.check_arithmetic hcheck
  calc
    actualVariation C.degree ≤
        rowVariation (coneMomentEnclosure s).approximation C.degree +
          coneResidualBound s *
            (1 + 2 * coneResidualBound s) ^ C.degree := hactual
    _ ≤ (C.rowUpper : ℝ) + (C.tail : ℝ) := by
      linarith
    _ ≤ (C.target : ℝ) := hrat

end

end RationalRowPacket

noncomputable section

/-- The remaining global input is a *cofinal series* of separately
validated rational packets. Unlike a standalone packet, this is a
semantic all-order statement, and is not asserted as a theorem. -/
def CofinalSoundRationalRowPackets : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (C : RationalRowPacket)
      (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ),
      n ≤ C.degree ∧
      C.check = true ∧
      (∀ i ∈ s, lower i ≤ (canonicalNode i).re) ∧
      C.NominalSound s ∧
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ C.degree ≤
          (C.tail : ℝ) ∧
      (C.target : ℝ) ≤ 1 + ε

/-- Every cofinal family of *sound*, finitely checked rational packets
closes the literal native RH endpoint. Its existence is intentionally
an open premise, not a checkable finite witness. -/
theorem nativeRH_of_cofinalSoundRationalRowPackets
    (h : CofinalSoundRationalRowPackets) :
    _root_.RiemannHypothesis := by
  apply nativeRH_of_cofinal_actualVariation_near_one
  intro n ε hε
  obtain ⟨C, s, lower, hn, hcheck, hlower, hnominal, htail, htarget⟩ :=
    h n ε hε
  exact ⟨C.degree, hn,
    (C.actualVariation_le_target_of_check s lower hlower
      hnominal htail hcheck).trans htarget⟩

end

end SmollReemanian
