import SmollReemanian.StrongPNTRegularizedCenterTransport
import SmollReemanian.StrongPNTRadiusThreeDisk
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius-three Cauchy control transported to the critical center

The W9-certified radius-three disk gives
  ||D^k Preg(3/2)|| <= k! C / 3^k
from an explicit boundary sphere constant C.

The exact center Taylor transport has displacement one.  Combining the two
produces the negative-binomial majorant
  (n! C / 3^n) * choose(m+n,n) * (1/3)^m.
Mathlib sums this exactly to
  (n! C / 3^n) * (3/2)^(n+1),
which equals 3*n!*C/2^(n+1).

Thus a single radius-three sphere constant gives exponentially DECAYING
center Taylor coefficients after factorial normalization.

The sphere constant itself is still an explicit arithmetic obligation.
No Bernstein contraction or RH claim is made here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- Factorial quotient written as the binomial factor needed by the
negative-binomial majorant. -/
theorem radiusThree_factorial_ratio_eq_choose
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

/-- Every shifted Taylor term is dominated by the radius-three
negative-binomial majorant. -/
theorem regularizedPrime_radiusThree_centerTaylor_term_norm_le
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : RegularizedPrimeSphereBoundThree C)
    (n m : ℕ) :
    ‖(m.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ m *
          iteratedDeriv (m + n)
            regularizedPrimeLogDerivative (3 / 2 : ℂ))‖ ≤
      ((n.factorial : ℝ) * C / (3 : ℝ) ^ n) *
        ((Nat.choose (m + n) n : ℝ) * (1 / 3 : ℝ) ^ m) := by
  have hD :=
    regularizedPrimeLogDerivative_deriv_bound_radiusThree
      C hC (m + n)
  have hfacm : (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹ := by positivity
  have hstep :
      (m.factorial : ℝ)⁻¹ *
          ‖iteratedDeriv (m + n)
            regularizedPrimeLogDerivative (3 / 2 : ℂ)‖ ≤
        (m.factorial : ℝ)⁻¹ *
          (((m + n).factorial : ℝ) * C /
            (3 : ℝ) ^ (m + n)) :=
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
            (3 : ℝ) ^ (m + n)) := hstep
    _ = ((n.factorial : ℝ) * C / (3 : ℝ) ^ n) *
        ((Nat.choose (m + n) n : ℝ) * (1 / 3 : ℝ) ^ m) := by
      have hratio :
          (m.factorial : ℝ)⁻¹ * ((m + n).factorial : ℝ) =
            (n.factorial : ℝ) * (Nat.choose (m + n) n : ℝ) := by
        simpa only [div_eq_mul_inv, mul_comm] using
          (radiusThree_factorial_ratio_eq_choose m n)
      rw [div_eq_mul_inv, ← inv_pow, pow_add]
      norm_num only [inv_ofNat]
      rw [← mul_assoc, hratio]
      ring

/-- Exact sum of the radius-three negative-binomial majorant. -/
theorem regularizedPrime_radiusThree_centerTaylor_majorant_hasSum
    (C : ℝ) (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        ((n.factorial : ℝ) * C / (3 : ℝ) ^ n) *
          ((Nat.choose (m + n) n : ℝ) * (1 / 3 : ℝ) ^ m))
      (((n.factorial : ℝ) * C / (3 : ℝ) ^ n) *
        (3 / 2 : ℝ) ^ (n + 1)) := by
  have hgeom :=
    hasSum_choose_mul_geometric_of_norm_lt_one'
      (R := ℝ) n (r := (1 / 3 : ℝ)) (by norm_num)
  have hscaled :=
    hgeom.mul_left ((n.factorial : ℝ) * C / (3 : ℝ) ^ n)
  have hinv :
      Ring.inverse (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ) := by
    norm_num
  rw [hinv] at hscaled
  exact hscaled

/-- A radius-three boundary constant controls every center derivative with
an exponentially decaying factorial-normalized envelope. -/
theorem regularizedPrime_center_deriv_bound_radiusThree
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : RegularizedPrimeSphereBoundThree C)
    (n : ℕ) :
    ‖iteratedDeriv n regularizedPrimeLogDerivative (1 / 2 : ℂ)‖ ≤
      ((n.factorial : ℝ) * C / (3 : ℝ) ^ n) *
        (3 / 2 : ℝ) ^ (n + 1) := by
  have hsum :=
    regularizedPrimeLogDerivative_centerTaylor_hasSum n
  have hmajor :=
    regularizedPrime_radiusThree_centerTaylor_majorant_hasSum C n
  exact hsum.norm_le_of_bounded hmajor
    (regularizedPrime_radiusThree_centerTaylor_term_norm_le
      C hC0 hC n)

end SmollReemanian
