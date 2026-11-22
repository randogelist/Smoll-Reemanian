import SmollReemanian.StrongPNTRegularizedCenterTransport
import SmollReemanian.StrongPNTCauchyEnvelope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-form center derivative bound from one Cauchy sphere bound

Combine:
1. the exact Taylor transport from s = 3/2 to s = 1/2;
2. the Cauchy derivative estimate at s = 3/2;
3. Mathlib's negative-binomial series.

For the n-th center derivative, the Taylor majorant is not merely geometric:
it contains choose(m+n,n).  Summing that factor exactly yields a closed
bound 4 * n! * C * 3^n for radius 4/3.

This is a CONDITIONAL analytic adapter.  It does not construct the sphere
bound C and does not prove Bernstein-window contraction or RH.
Only source-matched external CI may compile and audit.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- Factorial ratio appearing in the Taylor/Cauchy majorant. -/
theorem factorial_ratio_eq_choose
    (m n : ℕ) :
    ((m + n).factorial : ℝ) / (m.factorial : ℝ) =
      (n.factorial : ℝ) * (Nat.choose (m + n) n : ℝ) := by
  have hchoose :=
    Nat.cast_add_choose (K := ℝ) (a := n) (b := m)
  have hchoose' :
      (Nat.choose (m + n) n : ℝ) =
        ((m + n).factorial : ℝ) /
          ((n.factorial : ℝ) * (m.factorial : ℝ)) := by
    simpa only [Nat.add_comm] using hchoose
  rw [hchoose']
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hm, hn]
  ring

/-- Pointwise Taylor-term domination induced by a Cauchy sphere bound. -/
theorem regularizedPrime_centerTaylor_term_norm_le
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : RegularizedPrimeSphereBound C)
    (n m : ℕ) :
    ‖(m.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ m *
          iteratedDeriv (m + n)
            regularizedPrimeLogDerivative (3 / 2 : ℂ))‖ ≤
      ((n.factorial : ℝ) * C * (3 / 4 : ℝ) ^ n) *
        ((Nat.choose (m + n) n : ℝ) * (3 / 4 : ℝ) ^ m) := by
  have hD :=
    regularizedPrimeLogDerivative_deriv_bound_of_sphereBound
      C hC (m + n)
  have hfacm : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹ := by positivity
  have hstep :
      (m.factorial : ℝ)⁻¹ *
          ‖iteratedDeriv (m + n)
            regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
        (m.factorial : ℝ)⁻¹ *
          (((m + n).factorial : ℝ) * C /
            (4 / 3 : ℝ) ^ (m + n)) :=
    mul_le_mul_of_nonneg_left hD hfacm
  calc
    ‖(m.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ m *
          iteratedDeriv (m + n)
            regularizedPrimeLogDerivative (3 / 2 : ℂ))‖ =
      (m.factorial : ℝ)⁻¹ *
        ‖iteratedDeriv (m + n)
          regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ := by
      simp [norm_mul]
    _ ≤ (m.factorial : ℝ)⁻¹ *
          (((m + n).factorial : ℝ) * C /
            (4 / 3 : ℝ) ^ (m + n)) := hstep
    _ = ((n.factorial : ℝ) * C * (3 / 4 : ℝ) ^ n) *
        ((Nat.choose (m + n) n : ℝ) * (3 / 4 : ℝ) ^ m) := by
      have hratio :
          (m.factorial : ℝ)⁻¹ * ((m + n).factorial : ℝ) =
            (n.factorial : ℝ) * (Nat.choose (m + n) n : ℝ) := by
        simpa only [div_eq_mul_inv, mul_comm] using
          (factorial_ratio_eq_choose m n)
      rw [div_eq_mul_inv, inv_pow, inv_div, pow_add]
      norm_num only [OfNat.ofNat, Nat.cast_ofNat]
      rw [← mul_assoc, hratio]
      ring

/-- Exact negative-binomial majorant for the center Taylor series. -/
theorem regularizedPrime_centerTaylor_majorant_hasSum
    (C : ℝ) (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        ((n.factorial : ℝ) * C * (3 / 4 : ℝ) ^ n) *
          ((Nat.choose (m + n) n : ℝ) * (3 / 4 : ℝ) ^ m))
      (4 * (n.factorial : ℝ) * C * 3 ^ n) := by
  have hgeom :=
    hasSum_choose_mul_geometric_of_norm_lt_one'
      (R := ℝ) n (r := (3 / 4 : ℝ)) (by norm_num)
  have hscaled :=
    hgeom.mul_left
      ((n.factorial : ℝ) * C * (3 / 4 : ℝ) ^ n)
  convert hscaled using 1
  rw [show Ring.inverse (1 - (3 / 4 : ℝ)) = 4 by norm_num]
  rw [pow_succ, div_pow]
  norm_num
  ring

/-- A single explicit sphere bound yields a closed-form bound on every
regularized-prime derivative at the critical-center point s = 1/2. -/
theorem regularizedPrime_center_deriv_bound_of_sphereBound
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : RegularizedPrimeSphereBound C)
    (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)‖ ≤
      4 * (n.factorial : ℝ) * C * 3 ^ n := by
  have hsum :=
    regularizedPrimeLogDerivative_centerTaylor_hasSum n
  have hmajor :=
    regularizedPrime_centerTaylor_majorant_hasSum C n
  exact hsum.norm_le_of_bounded hmajor
    (regularizedPrime_centerTaylor_term_norm_le C hC0 hC n)

end SmollReemanian
