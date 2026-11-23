import SmollReemanian.StrongPNTGeometricCofinal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# W9-seeded sparse Bernstein-variation route

This module isolates a deliberately weak post-W9 target.  It is enough to
bound the literal actual-xi Bernstein variation only at the sparse degrees
`4 ^ m`, with growth at most `B ^ (2 ^ m)`.  Monotonicity then fills the gaps
and gives subexponential variation, hence the existing literal Mathlib RH
endpoint.

The final finite-prefix schedule remains an explicit all-order mathematical
premise.  No concrete schedule, finite global witness, or unconditional RH
proof is asserted here.

Prepared without local Lean, Lake, or local kernel execution.  Only an
authorized source-matched external compiler and axiom audit may assign a
verified status.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Sparse upper growth sampled at `16, 256, 4096, ...`.
The exponent `2 ^ m` is the square root of the sampled degree `4 ^ m`. -/
def QuarticVariationEnvelope (V : ℕ → ℝ) (B : ℕ) : Prop :=
  1 ≤ B ∧
    ∀ m : ℕ, 2 ≤ m → V (4 ^ m) ≤ (B : ℝ) ^ (2 ^ m)

/-- A quartically sampled `exp (O (sqrt N))` bound and monotonicity imply
subexponential growth at every index. -/
theorem subexponential_of_quarticVariationEnvelope
    {V : ℕ → ℝ} (hmono : Monotone V) (B : ℕ)
    (hB : QuarticVariationEnvelope V B) :
    Subexponential V := by
  apply subexponential_of_eventual_exp_upper
  intro ε hε
  have hBposNat : 0 < B := lt_of_lt_of_le Nat.zero_lt_one hB.1
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBposNat
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * Real.log (B : ℝ)) / ε)
  let M : ℕ := max 2 k
  apply eventually_atTop.mpr
  refine ⟨4 ^ M, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by
    have hpowPos : 0 < 4 ^ M := pow_pos (by norm_num) M
    exact ne_of_gt (hpowPos.trans_le hn)
  let m : ℕ := Nat.log 4 n
  have hMm : M ≤ m := by
    exact Nat.le_log_of_pow_le (by norm_num) hn
  have hm2 : 2 ≤ m := (le_max_left 2 k).trans hMm
  have hkm : k ≤ m := (le_max_right 2 k).trans hMm
  have hn_upper : n ≤ 4 ^ (m + 1) := by
    exact (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hsample : V (4 ^ (m + 1)) ≤ (B : ℝ) ^ (2 ^ (m + 1)) :=
    hB.2 (m + 1) (by omega)
  have hkpow : k ≤ 2 ^ m := by
    calc
      k ≤ 2 ^ k := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
  have hkpowR : (k : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hkpow
  have hratio : 2 * Real.log (B : ℝ) < (k : ℝ) * ε := by
    exact (div_lt_iff₀ hε).mp hk
  have hbase :
      2 * Real.log (B : ℝ) ≤ ε * ((2 ^ m : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hkpowR hε.le
    nlinarith
  have htwoNonneg : 0 ≤ ((2 ^ m : ℕ) : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hbase htwoNonneg
  have htwoNat : 2 ^ (m + 1) = 2 ^ m * 2 := by
    rw [pow_succ]
  have htwoR :
      ((2 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * 2 := by
    exact_mod_cast htwoNat
  have hfourNat : 4 ^ m = (2 ^ m) * (2 ^ m) := by
    calc
      4 ^ m = (2 * 2) ^ m := by norm_num
      _ = (2 ^ m) * (2 ^ m) := by rw [mul_pow]
  have hfourR :
      ((4 ^ m : ℕ) : ℝ) =
        ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hfourNat
  have hlogBound :
      ((2 ^ (m + 1) : ℕ) : ℝ) * Real.log (B : ℝ) ≤
        ε * ((4 ^ m : ℕ) : ℝ) := by
    rw [htwoR, hfourR]
    nlinarith
  have hpowExp :
      (B : ℝ) ^ (2 ^ (m + 1)) ≤
        Real.exp (ε * ((4 ^ m : ℕ) : ℝ)) := by
    apply (Real.log_le_iff_le_exp (pow_pos hBpos _)).mp
    rw [Real.log_pow]
    exact hlogBound
  have hpowLower : 4 ^ m ≤ n := Nat.pow_log_le_self 4 hn0
  have hpowLowerR : ((4 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hpowLower
  have hexpMono :
      Real.exp (ε * ((4 ^ m : ℕ) : ℝ)) ≤
        Real.exp (ε * (n : ℝ)) := by
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hpowLowerR hε.le)
  exact (hmono hn_upper).trans (hsample.trans (hpowExp.trans hexpMono))

/-- Sparse growth of the literal actual-xi variation implies its existing
subexponential endpoint. -/
theorem actual_subexponential_of_quarticVariationEnvelope
    (B : ℕ) (hB : QuarticVariationEnvelope actualVariation B) :
    Subexponential actualVariation :=
  subexponential_of_quarticVariationEnvelope
    ActualSpectralCalibration.variation_monotone B hB

/-- Sparse growth of the literal actual-xi variation closes literal Mathlib RH. -/
theorem nativeRH_of_actual_quarticVariationEnvelope
    (B : ℕ) (hB : QuarticVariationEnvelope actualVariation B) :
    _root_.RiemannHypothesis :=
  canonical_actual_subexponential_iff_nativeRH.mp
    (actual_subexponential_of_quarticVariationEnvelope B hB)

/-- The existing W9 finite-spectral-prefix upper bound, named as one scalar
expression for sparse witness generation. -/
def w9SparseVariationUpper
    (s : Finset ActualPairIndex) (N : ℕ) : ℝ :=
  rowVariation (coneMomentEnclosure s).approximation N +
    coneResidualBound s * (1 + 2 * coneResidualBound s) ^ N

/-- Every finite canonical-node prefix supplies an unconditional upper bound
for the unchanged literal actual-xi Bernstein variation. -/
theorem actualVariation_le_w9SparseVariationUpper
    (s : Finset ActualPairIndex) (N : ℕ) :
    actualVariation N ≤ w9SparseVariationUpper s N := by
  exact actualVariation_le_cone_nominal_plus_geometric s N

/-- The sole remaining schedule: one fixed natural base and one finite
canonical-node prefix at every quartic sample degree. -/
def W9SparseVariationSchedule (B : ℕ) : Prop :=
  1 ≤ B ∧
    ∀ m : ℕ, 2 ≤ m →
      ∃ s : Finset ActualPairIndex,
        w9SparseVariationUpper s (4 ^ m) ≤ (B : ℝ) ^ (2 ^ m)

/-- A finite-prefix sparse schedule supplies the abstract quartic envelope. -/
theorem quarticVariationEnvelope_of_w9SparseVariationSchedule
    (B : ℕ) (h : W9SparseVariationSchedule B) :
    QuarticVariationEnvelope actualVariation B := by
  refine ⟨h.1, ?_⟩
  intro m hm
  obtain ⟨s, hs⟩ := h.2 m hm
  exact (actualVariation_le_w9SparseVariationUpper s (4 ^ m)).trans hs

/-- Final conditional adapter.  The all-order finite-prefix schedule remains
visible and is not constructed by this theorem. -/
theorem nativeRH_of_w9SparseVariationSchedule
    (B : ℕ) (h : W9SparseVariationSchedule B) :
    _root_.RiemannHypothesis :=
  nativeRH_of_actual_quarticVariationEnvelope B
    (quarticVariationEnvelope_of_w9SparseVariationSchedule B h)

end SmollReemanian
