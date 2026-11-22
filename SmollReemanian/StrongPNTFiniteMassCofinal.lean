import SmollReemanian.StrongPNTGeometricCofinal
import SmollReemanian.StrongPNTMassGeometric

/-!
# Finite lower-mass dual certificate and cofinal RH route

The verified W9 cone plus canonical spectral mass one turn finite
lower bounds on actual canonical-node real parts into a geometric
upper error radius. The exact binomial error theorem and cofinal
variation squeeze then yield an explicit conditional RH endpoint.

The input remains semantic: it quantifies over arbitrarily large
finite node sets, their certified actual-node coordinate bounds,
and their nominal row estimates. The finite sound witness generator
producing those facts is not constructed here.

Local Lean and Lake execution, including local kernel audits, are
prohibited. Use only matched external CI to verify this source.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Explicit scalar upper-row certificate: finite spectral nominal
variation plus the geometric error computed from lower node masses. -/
def finiteMassNominalRowUpper
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (N : ℕ) : ℝ :=
  rowVariation (coneMomentEnclosure s).approximation N +
    finiteMassGeometricRadius s lower *
      (1 + 2 * finiteMassGeometricRadius s lower) ^ N

/-- The literal actual xi Bernstein variation is bounded by the finite
mass certificate, provided the listed lower node bounds are sound. -/
theorem actualVariation_le_finiteMassNominalRowUpper
    (s : Finset ActualPairIndex) (lower : ActualPairIndex → ℝ)
    (hlower : ∀ i ∈ s, lower i ≤ (canonicalNode i).re)
    (N : ℕ) :
    actualVariation N ≤ finiteMassNominalRowUpper s lower N := by
  unfold finiteMassNominalRowUpper
  calc
    actualVariation N ≤
      rowVariation (coneMomentEnclosure s).approximation N +
        coneResidualBound s * (1 + 2 * coneResidualBound s) ^ N :=
      actualVariation_le_cone_nominal_plus_geometric s N
    _ ≤ rowVariation (coneMomentEnclosure s).approximation N +
        finiteMassGeometricRadius s lower *
          (1 + 2 * finiteMassGeometricRadius s lower) ^ N :=
      add_le_add_right
        (coneGeometricRowError_le_finiteMassMajorant s lower hlower N)
        (rowVariation (coneMomentEnclosure s).approximation N)

/-- The desired witness-search target is cofinal finite mass/nominal row
certification, not a claim that bare PNT automatically implies RH. -/
def CofinalFiniteMassSpectralSqueeze : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (s : Finset ActualPairIndex)
      (lower : ActualPairIndex → ℝ),
      n ≤ N ∧
        (∀ i ∈ s, lower i ≤ (canonicalNode i).re) ∧
        finiteMassNominalRowUpper s lower N ≤ 1 + ε

/-- The exact finite-mass dual-certificate interface implies literal
RH, conditional on an all-order cofinal certificate generator. -/
theorem nativeRH_of_cofinalFiniteMassSpectralSqueeze
    (h : CofinalFiniteMassSpectralSqueeze) :
    _root_.RiemannHypothesis := by
  apply nativeRH_of_cofinal_actualVariation_near_one
  intro n ε hε
  obtain ⟨N, s, lower, hn, hlower, hupper⟩ := h n ε hε
  exact ⟨N, hn,
    (actualVariation_le_finiteMassNominalRowUpper s lower hlower N).trans
      hupper⟩

end SmollReemanian
