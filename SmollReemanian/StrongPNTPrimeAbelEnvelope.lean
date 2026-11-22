import SmollReemanian.StrongPNTShiftedTaylor
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Actual Chebyshev strong-PNT envelope and finite Abel arithmetic

The explicit strong-PNT bound remains a visible structure hypothesis.
No bound on actual xi moments or uniform Bernstein contraction is proved.
Only matching external CI may compile and audit this Lean source.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- Classical strong-PNT decay factor. -/
def strongPNTDecay (c x : ℝ) : ℝ :=
  Real.exp (-c * Real.sqrt (Real.log x))

theorem strongPNTDecay_pos (c x : ℝ) : 0 < strongPNTDecay c x :=
  Real.exp_pos _

/-- The decay factor is antitone on the positive logarithmic ray. -/
theorem strongPNTDecay_antitone
    (c X x : ℝ) (hc : 0 ≤ c) (hX : 1 ≤ X) (hXx : X ≤ x) :
    strongPNTDecay c x ≤ strongPNTDecay c X := by
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog : Real.log X ≤ Real.log x := Real.log_le_log hXpos hXx
  have hsqrt : Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log x) :=
    Real.sqrt_le_sqrt hlog
  have hmul : c * Real.sqrt (Real.log X) ≤
      c * Real.sqrt (Real.log x) :=
    mul_le_mul_of_nonneg_left hsqrt hc
  unfold strongPNTDecay
  exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using (neg_le_neg hmul))

theorem strongPNTDecay_le_one
    (c x : ℝ) (hc : 0 ≤ c) (hx : 1 ≤ x) :
    strongPNTDecay c x ≤ 1 := by
  have hprod : 0 ≤ c * Real.sqrt (Real.log x) :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  have hneg : -(c * Real.sqrt (Real.log x)) ≤ 0 :=
    neg_nonpos.mpr hprod
  unfold strongPNTDecay
  calc
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by simpa only [neg_mul] using hneg)
    _ = 1 := by simp

/-- An explicit strong-PNT estimate on literal Chebyshev.psi.
The existence of this datum remains an external mathematical obligation. -/
structure StrongPNTExplicitBound where
  amplitude : ℝ
  rate : ℝ
  start : ℝ
  amplitude_nonneg : 0 ≤ amplitude
  rate_pos : 0 < rate
  start_ge_one : 1 ≤ start
  error_bound : ∀ x : ℝ, start ≤ x →
    |Chebyshev.psi x - x| ≤ amplitude * x * strongPNTDecay rate x

namespace StrongPNTExplicitBound

/-- Freeze the decaying factor at a cutoff for Abel summation. -/
theorem error_le_frozen (D : StrongPNTExplicitBound)
    (X x : ℝ) (hstart : D.start ≤ X) (hXx : X ≤ x) :
    |Chebyshev.psi x - x| ≤
      (D.amplitude * strongPNTDecay D.rate X) * x := by
  have hXone : 1 ≤ X := le_trans D.start_ge_one hstart
  have hxnonneg : 0 ≤ x :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_trans hXone hXx)
  have hdecay : strongPNTDecay D.rate x ≤ strongPNTDecay D.rate X :=
    strongPNTDecay_antitone D.rate X x D.rate_pos.le hXone hXx
  calc
    |Chebyshev.psi x - x| ≤
        D.amplitude * x * strongPNTDecay D.rate x :=
      D.error_bound x (le_trans hstart hXx)
    _ ≤ D.amplitude * x * strongPNTDecay D.rate X :=
      mul_le_mul_of_nonneg_left hdecay
        (mul_nonneg D.amplitude_nonneg hxnonneg)
    _ = (D.amplitude * strongPNTDecay D.rate X) * x := by ring

end StrongPNTExplicitBound

/-- Finite generic summatory function. -/
def finitePrimeWeightSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), a n

theorem finitePrimeWeightSum_succ (a : ℕ → ℝ) (N : ℕ) :
    finitePrimeWeightSum a (N + 1) =
      finitePrimeWeightSum a N + a (N + 1) := by
  simp only [finitePrimeWeightSum, Finset.sum_range_succ]

/-- Exact finite partial summation for arbitrary real coefficients. -/
theorem finiteAbelSum (a f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), a n * f n) =
      finitePrimeWeightSum a N * f N +
        ∑ n ∈ Finset.range N,
          finitePrimeWeightSum a n * (f n - f (n + 1)) := by
  induction N with
  | zero => simp [finitePrimeWeightSum]
  | succ N ih =>
      change (∑ n ∈ Finset.range (N + 2), a n * f n) =
        finitePrimeWeightSum a (N + 1) * f (N + 1) +
          ∑ n ∈ Finset.range (N + 1),
            finitePrimeWeightSum a n * (f n - f (n + 1))
      rw [Finset.sum_range_succ, ih, finitePrimeWeightSum_succ,
        Finset.sum_range_succ]
      ring

/-- Finite Abel summation with the literal von-Mangoldt weights. -/
theorem finiteVonMangoldtAbel (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      ArithmeticFunction.vonMangoldt n * f n) =
      finitePrimeWeightSum
        (fun n => ArithmeticFunction.vonMangoldt n) N * f N +
      ∑ n ∈ Finset.range N,
        finitePrimeWeightSum
          (fun k => ArithmeticFunction.vonMangoldt k) n *
            (f n - f (n + 1)) :=
  finiteAbelSum (fun n => ArithmeticFunction.vonMangoldt n) f N

end SmollReemanian
