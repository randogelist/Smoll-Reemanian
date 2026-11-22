import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega

/-!
# A finite arithmetic certificate for ten-factor cone positivity

`RawCertificate` contains only natural-number data.  For a slope `p / d`,
`powerPair d p k` is the integer recurrence for `(d + p * I)^k`.
The Boolean checker verifies, at every index through `rowBound + 1`,
nonnegative imaginary numerator and the strictly positive real margin

    marginNumerator * d^k <= marginDenominator * realNumerator.

The accepted data `w9 = (9, 5, 32, 1, 64)` therefore control ten factors.
`check_sound` and `re_pow_mul_nonneg_of_accepted` connect this actual finite
check to the complex conclusion; the acceptance test is not an unused tag.
The sector `84 * |im z| <= 13 * re z` is contained in the `5/32` sector.

This is a finite-degree result.  It contains no all-degree propagation.
Prepared source only: no compiler or kernel audit was executed locally.
-/

set_option autoImplicit false

namespace W9Certificate

/-- Raw finite data: the row bound, sector numerator and denominator,
and a positive rational lower margin for the real recurrence. -/
structure RawCertificate where
  rowBound : ℕ
  numerator : ℕ
  denominator : ℕ
  marginNumerator : ℕ
  marginDenominator : ℕ
  deriving DecidableEq, Repr

/-- Exact integer recurrence for the real and imaginary parts of
`(d + p * I)^k`.  No floating-point arithmetic is used. -/
def powerPair (d p : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
      let v := powerPair d p k
      ((d : ℤ) * v.1 - (p : ℤ) * v.2,
        (p : ℤ) * v.1 + (d : ℤ) * v.2)

def rawReal (c : RawCertificate) (k : ℕ) : ℤ :=
  (powerPair c.denominator c.numerator k).1

def rawImag (c : RawCertificate) (k : ℕ) : ℤ :=
  (powerPair c.denominator c.numerator k).2

private def checkAt (c : RawCertificate) (k : ℕ) : Bool :=
  decide (0 ≤ rawImag c k ∧
    (c.marginNumerator : ℤ) * (c.denominator : ℤ) ^ k ≤
      (c.marginDenominator : ℤ) * rawReal c k)

private def checkThrough (c : RawCertificate) : ℕ → Bool
  | 0 => checkAt c 0
  | k + 1 => checkThrough c k && checkAt c (k + 1)

/-- A finite, executable arithmetic predicate with no proof-valued input. -/
def check (c : RawCertificate) : Bool :=
  decide (0 < c.denominator ∧ 0 < c.marginNumerator ∧
    0 < c.marginDenominator) && checkThrough c (c.rowBound + 1)

/-- The requested raw W9 tuple, retaining its `1/64` margin. -/
def w9 : RawCertificate := ⟨9, 5, 32, 1, 64⟩

/-- Acceptance is a closed finite arithmetic calculation.
This proof is prepared for external compilation; it has not been run here. -/
theorem w9_accepted : check w9 = true := by
  norm_num [check, w9, checkThrough, checkAt, rawReal, rawImag, powerPair]

private theorem checkThrough_sound (c : RawCertificate) :
    ∀ n : ℕ, checkThrough c n = true →
      ∀ k : ℕ, k ≤ n → checkAt c k = true := by
  intro n
  induction n with
  | zero =>
      intro h k hk
      have hk0 : k = 0 := by omega
      subst k
      exact h
  | succ n ih =>
      intro h k hk
      have hs : checkThrough c n = true ∧ checkAt c (n + 1) = true := by
        simpa only [checkThrough, Bool.and_eq_true] using h
      by_cases hkn : k ≤ n
      · exact ih hs.1 k hkn
      · have hkeq : k = n + 1 := by omega
        subst k
        exact hs.2

noncomputable section

/-- Soundness of the finite checker: every admitted slope denominator is
strictly positive and every admitted imaginary numerator is nonnegative. -/
theorem check_sound (c : RawCertificate) (hc : check c = true) :
    0 < c.denominator ∧
      ∀ k : ℕ, k ≤ c.rowBound + 1 →
        0 < (rawReal c k : ℝ) ∧ 0 ≤ (rawImag c k : ℝ) := by
  have hs : decide (0 < c.denominator ∧ 0 < c.marginNumerator ∧
      0 < c.marginDenominator) = true ∧
      checkThrough c (c.rowBound + 1) = true := by
    simpa only [check, Bool.and_eq_true] using hc
  have hpos : 0 < c.denominator ∧ 0 < c.marginNumerator ∧
      0 < c.marginDenominator := of_decide_eq_true hs.1
  refine ⟨hpos.1, ?_⟩
  intro k hk
  have hchecked := checkThrough_sound c (c.rowBound + 1) hs.2 k hk
  have hat : 0 ≤ rawImag c k ∧
      (c.marginNumerator : ℤ) * (c.denominator : ℤ) ^ k ≤
        (c.marginDenominator : ℤ) * rawReal c k :=
    of_decide_eq_true hchecked
  have hd : 0 < (c.denominator : ℤ) := by exact_mod_cast hpos.1
  have hm : 0 < (c.marginNumerator : ℤ) := by exact_mod_cast hpos.2.1
  have he : 0 < (c.marginDenominator : ℤ) := by exact_mod_cast hpos.2.2
  have hleft : 0 < (c.marginNumerator : ℤ) * (c.denominator : ℤ) ^ k :=
    mul_pos hm (pow_pos hd k)
  have hright : 0 < (c.marginDenominator : ℤ) * rawReal c k :=
    lt_of_lt_of_le hleft hat.2
  have hreal : 0 < rawReal c k := by
    by_contra hn
    have hn' : rawReal c k ≤ 0 := le_of_not_gt hn
    have hbad : (c.marginDenominator : ℤ) * rawReal c k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos he.le hn'
    exact (not_lt_of_ge hbad) hright
  constructor
  · exact_mod_cast hreal
  · exact_mod_cast hat.1

/-- A closed right-half-plane sector with slope `s`. -/
def InCone (s : ℝ) (z : ℂ) : Prop :=
  0 ≤ z.re ∧ |z.im| ≤ s * z.re

private theorem cone_mul {s t : ℝ} {z w : ℂ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hden : 0 < 1 - s * t)
    (hz : InCone s z) (hw : InCone t w) :
    InCone ((s + t) / (1 - s * t)) (z * w) := by
  have hprod : |z.im| * |w.im| ≤ s * t * (z.re * w.re) := by
    calc
      |z.im| * |w.im| ≤ (s * z.re) * (t * w.re) :=
        mul_le_mul hz.2 hw.2 (abs_nonneg _) (mul_nonneg hs hz.1)
      _ = s * t * (z.re * w.re) := by ring
  have hcross : z.im * w.im ≤ |z.im| * |w.im| := by
    simpa only [abs_mul] using le_abs_self (z.im * w.im)
  have hreal : (1 - s * t) * (z.re * w.re) ≤ (z * w).re := by
    rw [Complex.mul_re]
    nlinarith only [hprod, hcross]
  have himag : |(z * w).im| ≤ (s + t) * (z.re * w.re) := by
    rw [Complex.mul_im]
    calc
      |z.re * w.im + z.im * w.re| ≤
          |z.re * w.im| + |z.im * w.re| := abs_add_le _ _
      _ = z.re * |w.im| + |z.im| * w.re := by
        rw [abs_mul, abs_mul, abs_of_nonneg hz.1, abs_of_nonneg hw.1]
      _ ≤ z.re * (t * w.re) + (s * z.re) * w.re :=
        add_le_add (mul_le_mul_of_nonneg_left hw.2 hz.1)
          (mul_le_mul_of_nonneg_right hz.2 hw.1)
      _ = (s + t) * (z.re * w.re) := by ring
  have hscaledImag := mul_le_mul_of_nonneg_left himag hden.le
  have hscaledReal := mul_le_mul_of_nonneg_left hreal (add_nonneg hs ht)
  have hbound : (1 - s * t) * |(z * w).im| ≤ (s + t) * (z * w).re := by
    nlinarith only [hscaledImag, hscaledReal]
  constructor
  · exact (mul_nonneg hden.le (mul_nonneg hz.1 hw.1)).trans hreal
  · calc
      |(z * w).im| ≤ ((s + t) * (z * w).re) / (1 - s * t) := by
        apply (le_div_iff₀ hden).2
        nlinarith only [hbound]
      _ = ((s + t) / (1 - s * t)) * (z * w).re := by ring

private def slope (c : RawCertificate) (k : ℕ) : ℝ :=
  (rawImag c k : ℝ) / (rawReal c k : ℝ)

private theorem rawReal_succ_cast (c : RawCertificate) (k : ℕ) :
    (rawReal c (k + 1) : ℝ) =
      (c.denominator : ℝ) * (rawReal c k : ℝ) -
        (c.numerator : ℝ) * (rawImag c k : ℝ) := by
  simp only [rawReal, rawImag, powerPair]
  push_cast <;> rfl

private theorem rawImag_succ_cast (c : RawCertificate) (k : ℕ) :
    (rawImag c (k + 1) : ℝ) =
      (c.numerator : ℝ) * (rawReal c k : ℝ) +
        (c.denominator : ℝ) * (rawImag c k : ℝ) := by
  simp only [rawReal, rawImag, powerPair]
  push_cast <;> rfl

private theorem cone_step (c : RawCertificate) (hc : check c = true)
    (n : ℕ) (hn : n < c.rowBound + 1) {z w : ℂ}
    (hz : InCone (slope c n) z)
    (hw : InCone ((c.numerator : ℝ) / (c.denominator : ℝ)) w) :
    InCone (slope c (n + 1)) (z * w) := by
  have hdata := check_sound c hc
  have hd : 0 < (c.denominator : ℝ) := by exact_mod_cast hdata.1
  have hcurrent := hdata.2 n (by omega)
  have hnext := hdata.2 (n + 1) (by omega)
  have hden_identity :
      1 - slope c n * ((c.numerator : ℝ) / (c.denominator : ℝ)) =
        (rawReal c (n + 1) : ℝ) /
          ((rawReal c n : ℝ) * (c.denominator : ℝ)) := by
    rw [rawReal_succ_cast]
    unfold slope
    field_simp [ne_of_gt hcurrent.1, ne_of_gt hd] <;> ring
  have hden :
      0 < 1 - slope c n * ((c.numerator : ℝ) / (c.denominator : ℝ)) := by
    rw [hden_identity]
    exact div_pos hnext.1 (mul_pos hcurrent.1 hd)
  have hstep : slope c (n + 1) =
      (slope c n + (c.numerator : ℝ) / (c.denominator : ℝ)) /
        (1 - slope c n * ((c.numerator : ℝ) / (c.denominator : ℝ))) := by
    rw [hden_identity]
    unfold slope
    rw [rawImag_succ_cast]
    field_simp [ne_of_gt hcurrent.1, ne_of_gt hd, ne_of_gt hnext.1] <;> ring
  rw [hstep]
  exact cone_mul (div_nonneg hcurrent.2 hcurrent.1.le)
    (div_nonneg (Nat.cast_nonneg c.numerator) hd.le) hden hz hw

private theorem cone_powers_of_accepted (c : RawCertificate) (hc : check c = true)
    (z w : ℂ)
    (hz : InCone ((c.numerator : ℝ) / (c.denominator : ℝ)) z)
    (hw : InCone ((c.numerator : ℝ) / (c.denominator : ℝ)) w) :
    ∀ n : ℕ, n ≤ c.rowBound + 1 → ∀ a b : ℕ, a + b = n →
      InCone (slope c n) (z ^ a * w ^ b) := by
  intro n
  induction n with
  | zero =>
      intro _hn a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a
      subst b
      norm_num [InCone, slope, rawReal, rawImag, powerPair]
  | succ n ih =>
      intro hn a b hab
      have hnlt : n < c.rowBound + 1 := by omega
      by_cases ha : a = 0
      · subst a
        have hb : b = n + 1 := by omega
        subst b
        have hp := ih (by omega) 0 n (by omega)
        have hm := cone_step c hc n hnlt hp hw
        simpa only [Nat.succ_eq_add_one, pow_zero, one_mul, pow_succ] using hm
      · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha
        subst a
        have hp := ih (by omega) a' b (by omega)
        have hm := cone_step c hc n hnlt hp hz
        simpa only [Nat.succ_eq_add_one, pow_succ, mul_assoc, mul_comm,
          mul_left_comm] using hm

/-- Generic soundness: acceptance of raw arithmetic data controls every
product of at most `rowBound + 1` factors in the indicated cone. -/
theorem re_pow_mul_nonneg_of_accepted (c : RawCertificate) (hc : check c = true)
    (z w : ℂ) (a b : ℕ) (hdegree : a + b ≤ c.rowBound + 1)
    (hz : InCone ((c.numerator : ℝ) / (c.denominator : ℝ)) z)
    (hw : InCone ((c.numerator : ℝ) / (c.denominator : ℝ)) w) :
    0 ≤ (z ^ a * w ^ b).re := by
  exact (cone_powers_of_accepted c hc z w hz hw
    (a + b) hdegree a b rfl).1

/-- W9's finite ten-factor sign theorem for the actual `13/84` sector.
The proof consumes `w9_accepted` through generic certificate soundness. -/
theorem re_pow_mul_one_sub_nonneg (z : ℂ) (a b : ℕ)
    (hdegree : a + b ≤ 10)
    (hz : 84 * |z.im| ≤ 13 * z.re)
    (hc : 84 * |z.im| ≤ 13 * (1 - z.re)) :
    0 ≤ (z ^ a * (1 - z) ^ b).re := by
  have hzr : 0 ≤ z.re := by linarith [abs_nonneg z.im]
  have hwr : 0 ≤ 1 - z.re := by linarith [abs_nonneg z.im]
  have hzcone : InCone (5 / 32) z := by
    constructor
    · exact hzr
    · linarith
  have hwcone : InCone (5 / 32) (1 - z) := by
    constructor
    · simpa only [Complex.sub_re, Complex.one_re] using hwr
    · simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg,
        Complex.sub_re, Complex.one_re]
      linarith
  exact re_pow_mul_nonneg_of_accepted w9 w9_accepted z (1 - z) a b
    (by simpa [w9] using hdegree)
    (by simpa [w9] using hzcone)
    (by simpa [w9] using hwcone)

end

end W9Certificate
