import RH_HilbertLimit.Bernstein
import RH_HilbertLimit.TwoRoutes.BernsteinMomentLimit
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact degree-nine grid calibration and degree-ten freedom

These are finite algebraic identities for an arbitrary real moment sequence.
They make no assertion about actual xi/zeta moments or RH.  In particular, the
degree-nine grid's ordinary second moment is generally not the prescribed
second moment.  The perturbation calculation is explicitly scoped to the
transition from degree nine to degree ten.
-/

noncomputable section

open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- Falling factorial with natural subtraction, valued in the reals. -/
def fallingNat : ℕ → ℕ → ℝ
  | _, 0 => 1
  | n, k + 1 => (n : ℝ) * fallingNat (n - 1) k

@[simp] theorem fallingNat_zero (n : ℕ) : fallingNat n 0 = 1 := rfl

@[simp] theorem fallingNat_zero_succ (k : ℕ) : fallingNat 0 (k + 1) = 0 := by
  simp [fallingNat]

@[simp] theorem fallingNat_succ_succ (n k : ℕ) :
    fallingNat (n + 1) (k + 1) = ((n : ℝ) + 1) * fallingNat n k := by
  simp [fallingNat, Nat.cast_add, Nat.cast_one]

/-- Exact factorial calibration at every degree; no positivity is assumed. -/
theorem bernstein_factorial_calibration (u : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1), fallingNat j k * bernsteinWeight u N j) =
      fallingNat N k * u k := by
  induction k generalizing u N with
  | zero =>
      simpa only [fallingNat_zero, one_mul] using sum_bernsteinWeight_eq u N
  | succ k ih =>
      cases N with
      | zero => omega
      | succ N =>
          have hkN : k ≤ N := by omega
          calc
            (∑ j ∈ Finset.range (N + 1 + 1),
                fallingNat j (k + 1) * bernsteinWeight u (N + 1) j) =
                ∑ j ∈ Finset.range (N + 1),
                  fallingNat j k *
                    (((j : ℝ) + 1) * bernsteinWeight u (N + 1) (j + 1)) := by
              rw [Finset.sum_range_succ']
              simp only [fallingNat_succ_succ, fallingNat_zero_succ,
                zero_mul, add_zero]
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = ∑ j ∈ Finset.range (N + 1),
                fallingNat j k * (((N : ℝ) + 1) *
                  bernsteinWeight (TwoRoutes.shiftedMoments u) N j) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [TwoRoutes.bernsteinWeight_shift]
            _ = ((N : ℝ) + 1) *
                ∑ j ∈ Finset.range (N + 1),
                  fallingNat j k * bernsteinWeight (TwoRoutes.shiftedMoments u) N j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = ((N : ℝ) + 1) *
                (fallingNat N k * TwoRoutes.shiftedMoments u k) := by
              rw [ih (TwoRoutes.shiftedMoments u) N hkN]
            _ = fallingNat (N + 1) (k + 1) * u (k + 1) := by
              simp only [fallingNat_succ_succ, TwoRoutes.shiftedMoments]
              ring

/-- Ordinary moments of the finite signed Bernstein grid. -/
def gridMoment (u : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    bernsteinWeight u N j * ((j : ℝ) / (N : ℝ)) ^ k

/-- The degree-nine grid reproduces the prescribed first moment exactly. -/
theorem gridNine_first_moment (u : ℕ → ℝ) :
    gridMoment u 9 1 = u 1 := by
  norm_num [gridMoment, bernsteinWeight, Nat.choose, Finset.sum_range_succ] <;> ring

/-- Exact ordinary second-moment calibration of the degree-nine grid. -/
theorem gridNine_second_moment (u : ℕ → ℝ) :
    gridMoment u 9 2 = (8 / 9 : ℝ) * u 2 + (1 / 9 : ℝ) * u 1 := by
  norm_num [gridMoment, bernsteinWeight, Nat.choose, Finset.sum_range_succ] <;> ring

theorem gridNine_second_gap (u : ℕ → ℝ) :
    gridMoment u 9 2 - u 2 = (u 1 - u 2) / 9 := by
  rw [gridNine_second_moment]
  ring

/-- Equality of the grid's second moment with the input is an extra condition. -/
theorem gridNine_second_exact_iff (u : ℕ → ℝ) :
    gridMoment u 9 2 = u 2 ↔ u 1 = u 2 := by
  rw [gridNine_second_moment]
  constructor <;> intro h <;> linarith

/-- Equality of input moments through a degree fixes every weight at that degree. -/
theorem bernsteinWeight_congr_prefix (u v : ℕ → ℝ) (N j : ℕ)
    (hj : j ≤ N) (hprefix : ∀ n ≤ N, u n = v n) :
    bernsteinWeight u N j = bernsteinWeight v N j := by
  unfold bernsteinWeight
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [hprefix (j + r) (by omega)]

/-- Change the tenth moment, preserving every other input moment. -/
def perturbTenth (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  if n = 10 then u n + ε else u n

theorem perturbTenth_prefix (u : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : n ≤ 9) :
    perturbTenth u ε n = u n := by
  simp [perturbTenth, show n ≠ 10 by omega]

theorem perturbTenth_preserves_rows (u : ℕ → ℝ) (ε : ℝ) (N j : ℕ)
    (hN : N ≤ 9) (hj : j ≤ N) :
    bernsteinWeight (perturbTenth u ε) N j = bernsteinWeight u N j := by
  apply bernsteinWeight_congr_prefix (perturbTenth u ε) u N j hj
  intro n hn
  exact perturbTenth_prefix u ε n (by omega)

/-- The nonzero alternating binomial vector invisible to degree-nine coarsening. -/
def degreeTenKernel (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (Nat.choose 10 j : ℝ)

@[simp] theorem degreeTenKernel_zero : degreeTenKernel 0 = 1 := by
  norm_num [degreeTenKernel, Nat.choose]

/-- Exact change in the degree-ten row when only the tenth moment changes. -/
theorem perturbTenth_degree_ten (u : ℕ → ℝ) (ε : ℝ) (j : ℕ) (hj : j ≤ 10) :
    bernsteinWeight (perturbTenth u ε) 10 j =
      bernsteinWeight u 10 j + ε * degreeTenKernel j := by
  interval_cases j <;>
    norm_num [bernsteinWeight, perturbTenth, degreeTenKernel, Nat.choose,
      Finset.sum_range_succ] <;> ring

/-- Unnormalised kernel identity at the transition nine to ten. -/
theorem degreeTenKernel_coarsening (j : ℕ) (hj : j ≤ 9) :
    ((10 : ℝ) - j) * degreeTenKernel j +
      ((j : ℝ) + 1) * degreeTenKernel (j + 1) = 0 := by
  interval_cases j <;> norm_num [degreeTenKernel, Nat.choose]

/-- The degree-nine coarsening functional at one position. -/
def coarsenNine (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (((10 : ℝ) - j) / 10) * f j +
    (((j : ℝ) + 1) / 10) * f (j + 1)

/-- An arbitrary multiple of the alternating kernel leaves the parent unchanged. -/
theorem coarsenNine_add_kernel (f : ℕ → ℝ) (ε : ℝ) (j : ℕ) (hj : j ≤ 9) :
    coarsenNine (fun k => f k + ε * degreeTenKernel k) j = coarsenNine f j := by
  have hk := degreeTenKernel_coarsening j hj
  dsimp [coarsenNine]
  linear_combination (ε / 10) * hk

end SmollReemanian
