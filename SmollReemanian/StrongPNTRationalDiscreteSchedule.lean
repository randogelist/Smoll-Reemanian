import SmollReemanian.StrongPNTRationalMassPacket
import Mathlib.Tactic.Linarith

/-!
# Discrete countable strong-PNT rational packet schedule

A genuine finite witness machine should target integer precision levels
k = 1,2,3,..., rather than an arbitrary real epsilon parameter.

At every k, a separately sound finite rational mass/row packet whose
degree is >= k and whose target is <= 1 + 1/k suffices to prove native
RH, by the previously verified monotone Bernstein-variation squeeze.

This module formally removes the real-epsilon quantifier from the
witness format. It does NOT construct the required sound packets for
every k or silently assume any actual zero or PNT theorem.

Only source-matched external Lean CI may verify and audit this source.
Local Lean, Lake, and kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- The countable uniform target for a future terminating certificate
generator. Actual-moment and actual-zero soundness remain visible. -/
def DiscreteSoundRationalMassPackets : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ (C : RationalMassPacket) (s : Finset ActualPairIndex),
      k ≤ C.base.degree ∧
      C.check = true ∧
      (C.massLower : ℝ) ≤ ∑ i ∈ s, (canonicalNode i).re ∧
      C.base.NominalSound s ∧
      (C.base.target : ℝ) ≤ 1 + (1 : ℝ) / k

/-- Given any positive real epsilon and a lower degree cutoff,
there is an integer precision level k beyond both constraints. -/
theorem exists_discrete_precision_index
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ n ≤ k ∧ (1 : ℝ) / k ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let k : ℕ := m + n + 1
  have hkpos : 0 < k := by omega
  have hnk : n ≤ k := by omega
  have hmkNat : m ≤ k := by omega
  have hmkReal : (m : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hmkNat
  have hkReal : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.mpr hkpos
  have hdiv : (1 : ℝ) / ε < (k : ℝ) := hm.trans_le hmkReal
  have hprod : (1 : ℝ) < (k : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hdiv
  have hsmall : (1 : ℝ) / (k : ℝ) ≤ ε :=
    (div_le_iff₀ hkReal).mpr (by linarith)
  exact ⟨k, hkpos, hnk, hsmall⟩

/-- The discrete schedule of proof-free rational checks directly
satisfies the previously A-tier verified cofinal near-one criterion. -/
theorem cofinal_actualVariation_of_discreteSoundRationalMassPackets
    (h : DiscreteSoundRationalMassPackets) :
    CofinalNearOne actualVariation := by
  intro n ε hε
  obtain ⟨k, hkpos, hnk, hsmall⟩ :=
    exists_discrete_precision_index n ε hε
  obtain ⟨C, s, hdegree, hcheck, hMass, hNominal, htarget⟩ :=
    h k hkpos
  have hnC : n ≤ C.base.degree := hnk.trans hdegree
  have hactual := C.actualVariation_le_target_of_check
    s hMass hNominal hcheck
  refine ⟨C.base.degree, hnC, ?_⟩
  calc
    actualVariation C.base.degree ≤ (C.base.target : ℝ) := hactual
    _ ≤ 1 + (1 : ℝ) / k := htarget
    _ ≤ 1 + ε := by linarith

/-- One sound accepted finite packet at each integer precision level
would close the literal RiemannHypothesis proposition by the existing
A-tier HVR algebraic squeeze. No such universal packet generator is
constructed in this module. -/
theorem nativeRH_of_discreteSoundRationalMassPackets
    (h : DiscreteSoundRationalMassPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_cofinal_actualVariation_near_one
    (cofinal_actualVariation_of_discreteSoundRationalMassPackets h)

end SmollReemanian
