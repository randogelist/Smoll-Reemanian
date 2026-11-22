import W9Certificate.Actual
import RH_HilbertLimit.ActualCancellationWitness

/-!
# Forward RH adapter from the verified cancellation-eight seed

The W9 certificate proves cancellation zero at indices zero through eight.
This module uses the last verified index, eight, as the base of a semantic
local-flux induction. A uniformly propagating good-row predicate then gives
an admissible actual cancellation budget and hence literal Mathlib RH through
the existing HVR endpoint.

The propagation law remains an explicit mathematical premise. No finite
checker acceptance, accepted global witness, or unconditional RH theorem is
asserted here.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace W9Certificate.Forward

open RH_HilbertLimit

/-- The eventual cancellation budget whose verified base is index eight. -/
def cutoffEightBudget (K : ℕ) : CancellationBudget := ⟨8, K⟩

/-- One actual Bernstein row satisfies the local telescoping inequalities. -/
def FluxGood (K : ℕ) (H : ℕ → ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ j : ℕ, j ≤ n →
    cancellationDefect actualNormalizedMoment n j ≤
      (K : ℝ) * |actualWeight n j| + (H n (j + 1) - H n j)) ∧
  H n (n + 1) ≤ H n 0

/-- A zero row cancellation forces every in-range nonnegative defect to vanish. -/
theorem cancellationDefect_eq_zero_of_rowCancellation_eq_zero
    (u : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n)
    (hrow : rowCancellation u n = 0) :
    cancellationDefect u n j = 0 := by
  have hsum :
      (∑ k ∈ Finset.range (n + 1), cancellationDefect u n k) = 0 := by
    simpa [rowCancellation] using hrow
  have hterms :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => cancellationDefect_nonneg u n k (by
        have hklt := Finset.mem_range.mp hk
        omega))).mp hsum
  exact hterms j (Finset.mem_range.mpr (by omega))

/-- One good row yields its scalar cancellation-budget inequality. -/
theorem rowCancellation_le_of_fluxGood
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n : ℕ)
    (hgood : FluxGood K H n) :
    rowCancellation actualNormalizedMoment n ≤ (K : ℝ) * actualVariation n := by
  exact rowCancellation_le_of_local_flux actualNormalizedMoment n (K : ℝ)
    (H n) hgood.1 hgood.2

/-- The verified W9 cancellation at index eight initializes every anchored
local flux whose eighth row is zero. -/
theorem fluxGood_eight_of_anchor
    (K : ℕ) (H : ℕ → ℕ → ℝ)
    (hanchor : ∀ j : ℕ, H 8 j = 0) :
    FluxGood K H 8 := by
  constructor
  · intro j hj
    have hrow : rowCancellation actualNormalizedMoment 8 = 0 :=
      W9Certificate.cancellation_eq_zero 8 (by omega)
    have hdef : cancellationDefect actualNormalizedMoment 8 j = 0 :=
      cancellationDefect_eq_zero_of_rowCancellation_eq_zero
        actualNormalizedMoment 8 j hj hrow
    rw [hdef, hanchor (j + 1), hanchor j]
    simp only [sub_self, add_zero]
    exact mul_nonneg (Nat.cast_nonneg K) (abs_nonneg _)
  · rw [hanchor (8 + 1), hanchor 0]

/-- The sole infinite semantic obligation after the verified index-eight base. -/
def FluxStepFromEight (K : ℕ) (H : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 8 ≤ n → FluxGood K H n → FluxGood K H (n + 1)

/-- Base plus the uniform successor gives every actual good row from index eight. -/
theorem fluxGood_of_anchor_and_step
    (K : ℕ) (H : ℕ → ℕ → ℝ)
    (hanchor : ∀ j : ℕ, H 8 j = 0)
    (hstep : FluxStepFromEight K H) :
    ∀ n : ℕ, 8 ≤ n → FluxGood K H n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fluxGood_eight_of_anchor K H hanchor
  | succ n hn ih => exact hstep n hn ih

/-- The same hypotheses give the HVR local-flux interface for cutoff eight. -/
theorem localFlux_of_anchor_and_step
    (K : ℕ) (H : ℕ → ℕ → ℝ)
    (hanchor : ∀ j : ℕ, H 8 j = 0)
    (hstep : FluxStepFromEight K H) :
    (cutoffEightBudget K).LocalFlux H := by
  have hall := fluxGood_of_anchor_and_step K H hanchor hstep
  constructor
  · intro n hn
    change 8 ≤ n at hn
    exact (hall n hn).1
  · intro n hn
    change 8 ≤ n at hn
    exact (hall n hn).2

/-- The cutoff-eight semantic induction yields an admissible actual budget. -/
theorem admissible_of_anchor_and_step
    (K : ℕ) (H : ℕ → ℕ → ℝ)
    (hanchor : ∀ j : ℕ, H 8 j = 0)
    (hstep : FluxStepFromEight K H) :
    (cutoffEightBudget K).Admissible := by
  exact cancellationBudget_admissible_of_local_flux
    (cutoffEightBudget K) H
    (localFlux_of_anchor_and_step K H hanchor hstep)

/-- Mid-tier forward endpoint: the verified W9 seed plus a uniform actual flux
successor suffices for literal Mathlib RH. -/
theorem nativeRH_of_anchor_and_step
    (K : ℕ) (H : ℕ → ℕ → ℝ)
    (hanchor : ∀ j : ℕ, H 8 j = 0)
    (hstep : FluxStepFromEight K H) :
    _root_.RiemannHypothesis := by
  exact nativeRH_of_admissible_cancellationBudget (cutoffEightBudget K)
    (admissible_of_anchor_and_step K H hanchor hstep)

/-- Finite expressions may be anchored definitionally by the factor `n - 8`. -/
def anchoredFlux (g : ℕ → ℕ → ℝ) (n j : ℕ) : ℝ :=
  ((n : ℝ) - 8) * g n j

@[simp] theorem anchoredFlux_eight (g : ℕ → ℕ → ℝ) (j : ℕ) :
    anchoredFlux g 8 j = 0 := by
  simp [anchoredFlux]

/-- Specialized forward endpoint for any finitely described generator once
its induced actual successor law has been proved. -/
theorem nativeRH_of_anchoredFlux_step
    (K : ℕ) (g : ℕ → ℕ → ℝ)
    (hstep : FluxStepFromEight K (anchoredFlux g)) :
    _root_.RiemannHypothesis := by
  exact nativeRH_of_anchor_and_step K (anchoredFlux g)
    (anchoredFlux_eight g) hstep

end W9Certificate.Forward
