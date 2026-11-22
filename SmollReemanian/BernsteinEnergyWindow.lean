import RH_HilbertLimit.Bernstein
import SmollReemanian.BernsteinEnergyBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Quadratic Bernstein energy — lead-support candidate

Prepared by static inspection only. No local Lean/Lake or local kernel audit.
This module proves a finite-dimensional real quadratic-window identity; it does
NOT construct an actual xi-moment bound or an unconditional RH proof.
The specialized binomial/actual-moment bridge remains a separate obligation.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- Energy of an arbitrary finite affine coefficient family. -/
def affineEnergy (s : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, (a j + c j * t) ^ 2

/-- Constant coefficient of the energy quadratic. -/
def baseEnergy (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ s, a j ^ 2

/-- Half the linear coefficient of the energy quadratic. -/
def crossEnergy (s : Finset ℕ) (a c : ℕ → ℝ) : ℝ :=
  ∑ j ∈ s, a j * c j

/-- Leading coefficient of the energy quadratic. -/
def coeffEnergy (s : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ j ∈ s, c j ^ 2

theorem affineEnergy_nonneg (s : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ) :
    0 ≤ affineEnergy s a c t := by
  unfold affineEnergy
  exact Finset.sum_nonneg (fun j hj => sq_nonneg (a j + c j * t))

theorem coeffEnergy_nonneg (s : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ coeffEnergy s c := by
  unfold coeffEnergy
  exact Finset.sum_nonneg (fun j hj => sq_nonneg (c j))

theorem affineEnergy_expand (s : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ) :
    affineEnergy s a c t =
      baseEnergy s a + 2 * t * crossEnergy s a c + t ^ 2 * coeffEnergy s c := by
  unfold affineEnergy baseEnergy crossEnergy coeffEnergy
  calc
    (∑ j ∈ s, (a j + c j * t) ^ 2) =
        ∑ j ∈ s, (a j ^ 2 + (2 * t) * (a j * c j) + t ^ 2 * c j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- General finite quadratic-energy window. Positivity is explicit. -/
theorem BERNSTEIN_ENERGY_WINDOW_GENERAL
    (s : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ)
    (hS : 0 < coeffEnergy s c) :
    affineEnergy s a c t =
      (baseEnergy s a - crossEnergy s a c ^ 2 / coeffEnergy s c) +
      coeffEnergy s c *
        (t + crossEnergy s a c / coeffEnergy s c) ^ 2 := by
  rw [affineEnergy_expand]
  have hne : coeffEnergy s c ≠ 0 := ne_of_gt hS
  field_simp [hne]
  ring

theorem BERNSTEIN_ENERGY_MIN_NONNEG
    (s : Finset ℕ) (a c : ℕ → ℝ)
    (hS : 0 < coeffEnergy s c) :
    0 ≤ baseEnergy s a - crossEnergy s a c ^ 2 / coeffEnergy s c := by
  let t : ℝ := -(crossEnergy s a c / coeffEnergy s c)
  have h := affineEnergy_nonneg s a c t
  rw [BERNSTEIN_ENERGY_WINDOW_GENERAL s a c t hS] at h
  have hc : t + crossEnergy s a c / coeffEnergy s c = 0 := by
    dsimp [t]
    ring
  simpa [hc] using h

theorem BERNSTEIN_ENERGY_WINDOW_IFF
    (s : Finset ℕ) (a c : ℕ → ℝ) (t cap : ℝ)
    (hS : 0 < coeffEnergy s c) :
    affineEnergy s a c t ≤ cap ↔
      coeffEnergy s c *
        (t + crossEnergy s a c / coeffEnergy s c) ^ 2 ≤
          cap - (baseEnergy s a - crossEnergy s a c ^ 2 / coeffEnergy s c) := by
  rw [BERNSTEIN_ENERGY_WINDOW_GENERAL s a c t hS]
  constructor <;> intro h <;> linarith

/-- The fixed leading coefficient of the Nth ordinary-moment lift. -/
def bernsteinLeadingCoeff (N j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (N - j) * (Nat.choose N j : ℝ)

/-- Bernstein coefficients with the degree-N moment set to zero. -/
def nextBernsteinBaseline (u : ℕ → ℝ) (N j : ℕ) : ℝ :=
  RH_HilbertLimit.bernsteinWeight (fun k => if k = N then 0 else u k) N j

/-- Finite quadratic proxy; equivalence to the actual moment lift is a
    separate required exact-algebra theorem, not assumed here. -/
def bernsteinEnergyWindowProxy (u : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  affineEnergy (Finset.range (N + 1))
    (nextBernsteinBaseline u N) (bernsteinLeadingCoeff N) t

end SmollReemanian
