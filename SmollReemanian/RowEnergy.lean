import W9Certificate.Actual
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Nlinarith

/-!
# A scalar Bernstein row-energy route to native RH

The row energy is the finite sum of squares of one Bernstein row.  It controls
the square of the row variation up to the row length.  Consequently, any
uniform natural bound on the actual row energies forces polynomial, hence
subexponential, variation growth and therefore literal Mathlib RH through the
existing analytic closure.

The W9 certificate supplies the unit energy bound through degree nine.  This
module isolates the exact remaining scalar successor statement: preservation
of the unit energy bound from row nine onward.  That semantic successor is
proved equivalent to native RH; no proof of the successor is supplied here.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Squared ℓ² energy of one finite Bernstein row. -/
def rowEnergy (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (bernsteinWeight u N j) ^ 2

/-- The literal row energy of the actual normalized xi moments. -/
def actualRowEnergy (N : ℕ) : ℝ :=
  rowEnergy actualNormalizedMoment N

/-- Row energy is nonnegative. -/
theorem rowEnergy_nonneg (u : ℕ → ℝ) (N : ℕ) :
    0 ≤ rowEnergy u N := by
  unfold rowEnergy
  exact Finset.sum_nonneg fun j hj => sq_nonneg _

/-- The ℓ² energy is at most the square of the ℓ¹ variation. -/
theorem rowEnergy_le_rowVariation_sq (u : ℕ → ℝ) (N : ℕ) :
    rowEnergy u N ≤ (rowVariation u N) ^ 2 := by
  unfold rowEnergy rowVariation
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.range (N + 1))
    (f := fun j => |bernsteinWeight u N j|)
    (fun j hj => abs_nonneg _)
  simpa only [sq_abs] using h

/-- Cauchy–Schwarz bounds the squared variation by row length times energy. -/
theorem rowVariation_sq_le_card_mul_rowEnergy (u : ℕ → ℝ) (N : ℕ) :
    (rowVariation u N) ^ 2 ≤ ((N : ℝ) + 1) * rowEnergy u N := by
  unfold rowEnergy rowVariation
  have h := sq_sum_le_card_mul_sum_sq
    (s := Finset.range (N + 1))
    (f := fun j => |bernsteinWeight u N j|)
  simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one, sq_abs] using h

/-- A uniform natural energy bound gives subexponential variation. -/
theorem subexponential_of_natural_rowEnergy_bound (u : ℕ → ℝ)
    (hbound : ∃ B : ℕ, ∀ N : ℕ, rowEnergy u N ≤ (B : ℝ)) :
    Subexponential (rowVariation u) := by
  rcases hbound with ⟨B, hB⟩
  intro ε hε
  let C : ℝ := 1 + (B : ℝ) + (B : ℝ) / ε
  have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have hdiv0 : 0 ≤ (B : ℝ) / ε := div_nonneg hB0 hε.le
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hbase : 1 + (B : ℝ) ≤ C := by
    dsimp [C]
    linarith
  have hCmul : C * ε = ε + (B : ℝ) * ε + (B : ℝ) := by
    dsimp [C]
    rw [add_mul, add_mul, div_mul_cancel₀ _ hε.ne']
    ring
  have hslope : (B : ℝ) ≤ C * ε := by
    rw [hCmul]
    nlinarith [mul_nonneg hB0 hε.le]
  refine ⟨C, hCpos, ?_⟩
  intro N
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hfactor0 : 0 ≤ (N : ℝ) + 1 := by positivity
  have hV0 : 0 ≤ rowVariation u N := rowVariation_nonneg u N
  have hV2 : (rowVariation u N) ^ 2 ≤
      ((N : ℝ) + 1) * (B : ℝ) := by
    exact (rowVariation_sq_le_card_mul_rowEnergy u N).trans
      (mul_le_mul_of_nonneg_left (hB N) hfactor0)
  have hpoly : rowVariation u N ≤
      1 + ((N : ℝ) + 1) * (B : ℝ) := by
    have hfactorB : 0 ≤ ((N : ℝ) + 1) * (B : ℝ) :=
      mul_nonneg hfactor0 hB0
    nlinarith [sq_nonneg (rowVariation u N - 1)]
  have hlinear :
      1 + ((N : ℝ) + 1) * (B : ℝ) ≤
        C * (1 + ε * (N : ℝ)) := by
    calc
      1 + ((N : ℝ) + 1) * (B : ℝ) =
          (1 + (B : ℝ)) + (B : ℝ) * (N : ℝ) := by ring
      _ ≤ C + (C * ε) * (N : ℝ) :=
        add_le_add hbase (mul_le_mul_of_nonneg_right hslope hN0)
      _ = C * (1 + ε * (N : ℝ)) := by ring
  have hexp : 1 + ε * (N : ℝ) ≤ Real.exp (ε * (N : ℝ)) := by
    simpa only [add_comm] using Real.add_one_le_exp (ε * (N : ℝ))
  calc
    rowVariation u N ≤ 1 + ((N : ℝ) + 1) * (B : ℝ) := hpoly
    _ ≤ C * (1 + ε * (N : ℝ)) := hlinear
    _ ≤ C * Real.exp (ε * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp hCpos.le

/-- A natural bound on all actual row energies implies native RH. -/
theorem nativeRH_of_natural_actualRowEnergy_bound
    (hbound : ∃ B : ℕ, ∀ N : ℕ, actualRowEnergy N ≤ (B : ℝ)) :
    _root_.RiemannHypothesis := by
  apply canonical_actual_subexponential_iff_nativeRH.mp
  apply subexponential_of_natural_rowEnergy_bound actualNormalizedMoment
  simpa only [actualRowEnergy] using hbound

/-- W9 supplies unit energy through degree nine. -/
theorem actualRowEnergy_le_one_through_nine (N : ℕ) (hN : N ≤ 9) :
    actualRowEnergy N ≤ 1 := by
  calc
    actualRowEnergy N ≤ (actualVariation N) ^ 2 := by
      simpa only [actualRowEnergy, actualVariation] using
        rowEnergy_le_rowVariation_sq actualNormalizedMoment N
    _ = 1 := by
      rw [W9Certificate.actualVariation_eq_one N hN]
      norm_num

/-- Under RH every actual row has energy at most one. -/
theorem actualRowEnergy_le_one_of_nativeRH
    (hRH : _root_.RiemannHypothesis) (N : ℕ) :
    actualRowEnergy N ≤ 1 := by
  calc
    actualRowEnergy N ≤ (actualVariation N) ^ 2 := by
      simpa only [actualRowEnergy, actualVariation] using
        rowEnergy_le_rowVariation_sq actualNormalizedMoment N
    _ = 1 := by
      rw [(canonical_actual_all_variation_one_iff_nativeRH.mpr hRH) N]
      norm_num

/-- The unit energy predicate at one actual row. -/
def EnergyGood (N : ℕ) : Prop :=
  actualRowEnergy N ≤ 1

/-- The scalar successor obligation after the W9 degree-nine seed. -/
def EnergyStepFromNine : Prop :=
  ∀ n : ℕ, 9 ≤ n → EnergyGood n → EnergyGood (n + 1)

/-- W9 initializes the scalar successor route. -/
theorem energyGood_nine : EnergyGood 9 := by
  exact actualRowEnergy_le_one_through_nine 9 (by omega)

/-- The scalar successor propagates the unit energy bound to every row. -/
theorem energyGood_all_of_step (hstep : EnergyStepFromNine) :
    ∀ N : ℕ, EnergyGood N := by
  intro N
  by_cases hN : N ≤ 9
  · exact actualRowEnergy_le_one_through_nine N hN
  · have h9N : 9 ≤ N := by omega
    induction N, h9N using Nat.le_induction with
    | base => exact energyGood_nine
    | succ n hn ih => exact hstep n hn ih

/-- The exact scalar successor statement is equivalent to native RH. -/
theorem energyStepFromNine_iff_nativeRH :
    EnergyStepFromNine ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hstep
    apply nativeRH_of_natural_actualRowEnergy_bound
    refine ⟨1, ?_⟩
    intro N
    exact energyGood_all_of_step hstep N
  · intro hRH n hn hgood
    exact actualRowEnergy_le_one_of_nativeRH hRH (n + 1)

/-- Equivalent all-order formulation using finite natural data plus a universal bound. -/
theorem exists_natural_actualRowEnergy_bound_iff_nativeRH :
    (∃ B : ℕ, ∀ N : ℕ, actualRowEnergy N ≤ (B : ℝ)) ↔
      _root_.RiemannHypothesis := by
  constructor
  · exact nativeRH_of_natural_actualRowEnergy_bound
  · intro hRH
    exact ⟨1, actualRowEnergy_le_one_of_nativeRH hRH⟩

end SmollReemanian
