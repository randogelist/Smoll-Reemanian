import SmollReemanian.StrongPNTGeometricBinomial

/-!
# Finite lower-mass certificate for the W9 spectral cone

A finite list of distinct actual canonical-node occurrences gives a
certified upper bound on the entire omitted mass, using the canonical
mass-one identity and W9's positive real cone.

No completeness theorem for the finite node set is required. Rational lower
bounds on the real coordinates give an explicit real upper tail radius.
Proving that a numerical zero certificate denotes these actual canonical
indices remains a separate mathematical obligation.

No local Lean/Lake execution; external native CI is the sole verifier.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- A finite collection of lower bounds for actual canonical node real
coordinates never exceeds the total canonical real mass one. -/
theorem finiteCanonicalLowerMass_le_one
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re) :
    (∑ i ∈ s, lower i) ≤ 1 := by
  calc
    (∑ i ∈ s, lower i) ≤
        ∑ i ∈ s, (canonicalNode i).re := by
          apply Finset.sum_le_sum
          intro i hi
          exact hlower i hi
    _ ≤ 1 := finite_re_sum_le_one s

/-- The W9 cone converts any finite real lower-mass certificate to an
upper bound on all omitted canonical-node norms, without a zero-count
or completeness premise. -/
theorem coneResidualBound_le_of_finiteLowerMass
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re) :
    coneResidualBound s ≤
      (85 / 84 : ℝ) * (1 - ∑ i ∈ s, lower i) := by
  have hsum : (∑ i ∈ s, lower i) ≤
      ∑ i ∈ s, (canonicalNode i).re := by
    apply Finset.sum_le_sum
    intro i hi
    exact hlower i hi
  unfold coneResidualBound coneResidualReal
  apply mul_le_mul_of_nonneg_left
  · linarith
  · norm_num

/-- An explicit finite mass lower bound enlarges the already verified W9
cone moment enclosure to a fully specified tail-radius expression. -/
theorem coneMomentError_le_of_finiteLowerMass
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (N : ℕ) :
    |actualNormalizedMoment N -
        (coneMomentEnclosure s).approximation N| ≤
      ((85 / 84 : ℝ) * (1 - ∑ i ∈ s, lower i)) ^ (N + 1) := by
  have hbase := coneMomentEnclosure_error s N
  have hrad := coneResidualBound_le_of_finiteLowerMass s lower hlower
  have h0 : 0 ≤ coneResidualBound s := coneResidualBound_nonneg s
  exact hbase.trans (pow_le_pow_left₀ h0 hrad (N + 1))

end SmollReemanian
