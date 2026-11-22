import SmollReemanian.StrongPNTGeometricBinomial
import SmollReemanian.StrongPNTFiniteMassBound
import Mathlib.Tactic.Linarith

/-!
# Finite-mass rational majorant for geometric Bernstein errors

For a finite set of actual canonical zero indices, the W9 cone controls
all omitted nodes by the uncollected positive real mass. Any certified
finite real lower bounds on the included nodes therefore give an
explicit majorant for the geometric Bernstein error of every row.

No completeness enumeration of the omitted zeros is assumed.
The numeric-to-canonical-index validation and the near-one nominal
Bernstein row certificate remain independent open inputs.

The algebra below does not assume RH or any strong-PNT theorem.
Only external source-matched Lean CI may compile and audit it.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Scalar majorant computed from finite lower bounds on actual node mass. -/
def finiteMassGeometricRadius
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ) : ℝ :=
  (85 / 84 : ℝ) * (1 - ∑ i ∈ s, lower i)

/-- A sound lower-mass certificate makes the majorant nonnegative. -/
theorem finiteMassGeometricRadius_nonneg
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re) :
    0 ≤ finiteMassGeometricRadius s lower := by
  unfold finiteMassGeometricRadius
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (finiteCanonicalLowerMass_le_one s lower hlower))

/-- The W9 residual radius is bounded by the finite mass majorant. -/
theorem coneResidualBound_le_finiteMassGeometricRadius
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re) :
    coneResidualBound s ≤ finiteMassGeometricRadius s lower :=
  coneResidualBound_le_of_finiteLowerMass s lower hlower

/-- The exact total Bernstein moment-error term is monotone with respect
to any certified nonnegative upper bound on the spectral radius. -/
theorem coneGeometricRowError_le_finiteMassMajorant
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (N : ℕ) :
    coneResidualBound s * (1 + 2 * coneResidualBound s) ^ N ≤
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ N := by
  have hrho : 0 ≤ coneResidualBound s :=
    coneResidualBound_nonneg s
  have hR : 0 ≤ finiteMassGeometricRadius s lower :=
    finiteMassGeometricRadius_nonneg s lower hlower
  have hle : coneResidualBound s ≤ finiteMassGeometricRadius s lower :=
    coneResidualBound_le_finiteMassGeometricRadius s lower hlower
  have hbase : 0 ≤ 1 + 2 * coneResidualBound s := by linarith
  have hbase_le : 1 + 2 * coneResidualBound s ≤
      1 + 2 * finiteMassGeometricRadius s lower := by linarith
  have hpow : (1 + 2 * coneResidualBound s) ^ N ≤
      (1 + 2 * finiteMassGeometricRadius s lower) ^ N :=
    pow_le_pow_left₀ hbase hbase_le N
  calc
    coneResidualBound s * (1 + 2 * coneResidualBound s) ^ N ≤
        finiteMassGeometricRadius s lower *
          (1 + 2 * coneResidualBound s) ^ N :=
      mul_le_mul_of_nonneg_right hle (pow_nonneg hbase N)
    _ ≤ finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ N :=
      mul_le_mul_of_nonneg_left hpow hR

/-- An explicit finite mass bound controls the sum of every Bernstein
coefficient's geometric radius, for any degree N. -/
theorem coneBernsteinTotalError_le_finiteMassMajorant
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      bernsteinMomentError (coneMomentEnclosure s).error N j) ≤
      finiteMassGeometricRadius s lower *
        (1 + 2 * finiteMassGeometricRadius s lower) ^ N := by
  rw [coneMomentEnclosure_error_eq_geometric s,
    sum_bernsteinMomentError_geometric]
  exact coneGeometricRowError_le_finiteMassMajorant s lower hlower N

end SmollReemanian
