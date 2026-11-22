import SmollReemanian.StrongPNTRationalRowPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof-free rational mass-and-row checker

The raw packet extends a finite rational nominal Bernstein-row packet
with a single rational lower bound on included canonical spectral real
mass. Its checker computes the W9 cone tail radius arithmetically and
checks the entire geometric tail budget. No real function, Prop, proof
field, infinite stream, RH or strong-PNT hypothesis is stored in data.

The soundness theorem accepts only TWO external semantic assertions:
* the proposed total lower mass is bounded above by the exact finite
  sum of actual canonical-node real coordinates;
* the proposed per-coefficient rational boxes contain the nominal
  finite spectral Bernstein row.

This theorem does NOT construct or accept these independent analytic
assertions. The old standalone tail premise is eliminated by checked
rational arithmetic and the verified W9 cone mass bound.

No local Lean/Lake execution or kernel audit; external matched CI only.
-/

set_option autoImplicit false
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- All finite rational fields. In particular, the lower spectral mass
is one rational number, not an embedded real-valued oracle. -/
structure RationalMassPacket where
  base : RationalRowPacket
  massLower : ℚ

namespace RationalMassPacket

/-- Rational W9-cone majorant for all omitted spectral nodes. -/
def massRadius (C : RationalMassPacket) : ℚ :=
  (85 / 84 : ℚ) * (1 - C.massLower)

/-- All checks here are terminating finite rational arithmetic. -/
def check (C : RationalMassPacket) : Bool :=
  decide (0 ≤ C.massRadius ∧
      C.massRadius * (1 + 2 * C.massRadius) ^ C.base.degree ≤
        C.base.tail) &&
    C.base.check

noncomputable section

/-- Explicitly extract the *numeric* tail-budget inequality from a
successful proof-free raw checker. -/
theorem check_numeric
    (C : RationalMassPacket) (hcheck : C.check = true) :
    0 ≤ C.massRadius ∧
    C.massRadius * (1 + 2 * C.massRadius) ^ C.base.degree ≤
      C.base.tail := by
  have hpair :
      decide (0 ≤ C.massRadius ∧
        C.massRadius * (1 + 2 * C.massRadius) ^ C.base.degree ≤
          C.base.tail) = true ∧ C.base.check = true := by
    simpa only [check, Bool.and_eq_true] using hcheck
  exact of_decide_eq_true hpair.1

/-- A successful combined check also verifies the underlying finite
array lengths and nominal-row arithmetic. -/
theorem base_check
    (C : RationalMassPacket) (hcheck : C.check = true) :
    C.base.check = true := by
  have hpair :
      decide (0 ≤ C.massRadius ∧
        C.massRadius * (1 + 2 * C.massRadius) ^ C.base.degree ≤
          C.base.tail) = true ∧ C.base.check = true := by
    simpa only [check, Bool.and_eq_true] using hcheck
  exact hpair.2

/-- Only the certified total mass of the included actual canonical
nodes is required; a complete zero enumeration is not a premise. -/
theorem coneResidualBound_le_massRadius
    (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re) :
    coneResidualBound s ≤ (C.massRadius : ℝ) := by
  have hcast : (C.massRadius : ℝ) =
      (85 / 84 : ℝ) * (1 - (C.massLower : ℝ)) := by
    simp only [massRadius, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    norm_num
  unfold coneResidualBound coneResidualReal
  rw [hcast]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  linarith

/-- Checkable rational mass radius controls the entire true geometric
tail, once the actual finite spectral mass bound is certified. -/
theorem true_geometric_tail_le_checked
    (C : RationalMassPacket) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hcheck : C.check = true) :
    coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
      (C.base.tail : ℝ) := by
  have hnum := C.check_numeric hcheck
  have hRnonneg : 0 ≤ (C.massRadius : ℝ) := by
    exact_mod_cast hnum.1
  have hrho : 0 ≤ coneResidualBound s :=
    coneResidualBound_nonneg s
  have hR : coneResidualBound s ≤ (C.massRadius : ℝ) :=
    C.coneResidualBound_le_massRadius s hMass
  have hbase : 0 ≤ 1 + 2 * coneResidualBound s := by linarith
  have hbase_le :
      1 + 2 * coneResidualBound s ≤
        1 + 2 * (C.massRadius : ℝ) := by linarith
  have hpowers : (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
      (1 + 2 * (C.massRadius : ℝ)) ^ C.base.degree :=
    pow_le_pow_left₀ hbase hbase_le C.base.degree
  have hnumeric :
      (C.massRadius : ℝ) *
        (1 + 2 * (C.massRadius : ℝ)) ^ C.base.degree ≤
      (C.base.tail : ℝ) := by
    exact_mod_cast hnum.2
  calc
    coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
      (C.massRadius : ℝ) *
        (1 + 2 * coneResidualBound s) ^ C.base.degree :=
      mul_le_mul_of_nonneg_right hR (pow_nonneg hbase _)
    _ ≤ (C.massRadius : ℝ) *
        (1 + 2 * (C.massRadius : ℝ)) ^ C.base.degree :=
      mul_le_mul_of_nonneg_left hpowers hRnonneg
    _ ≤ (C.base.tail : ℝ) := hnumeric

/-- The final finite rational checker gives a bound for the literal
actual xi Bernstein variation under two *independent* analytic
soundness premises. The geometric tail is checked internally. -/
theorem actualVariation_le_target_of_check
    (C : RationalMassPacket)
    (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.check = true) :
    actualVariation C.base.degree ≤ (C.base.target : ℝ) := by
  have hbox : rowVariation
      (coneMomentEnclosure s).approximation C.base.degree ≤
        (C.base.rowUpper : ℝ) :=
    C.base.nominalVariation_le_rowUpper s hNominal
  have htail : coneResidualBound s *
      (1 + 2 * coneResidualBound s) ^ C.base.degree ≤
        (C.base.tail : ℝ) :=
    C.true_geometric_tail_le_checked s hMass hcheck
  have hnumeric :
      (C.base.rowUpper : ℝ) + (C.base.tail : ℝ) ≤
      (C.base.target : ℝ) := by
    exact_mod_cast (C.base.check_arithmetic (C.base_check hcheck))
  calc
    actualVariation C.base.degree ≤
      rowVariation (coneMomentEnclosure s).approximation C.base.degree +
        coneResidualBound s *
          (1 + 2 * coneResidualBound s) ^ C.base.degree :=
      actualVariation_le_cone_nominal_plus_geometric s C.base.degree
    _ ≤ (C.base.rowUpper : ℝ) + (C.base.tail : ℝ) :=
      add_le_add hbox htail
    _ ≤ (C.base.target : ℝ) := hnumeric

end

end RationalMassPacket

end SmollReemanian
