import SmollReemanian.StrongPNTShiftedTaylor
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Asymptotics.Defs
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

/-- Exact match between the finite von-Mangoldt partial sum and the literal
Chebyshev summatory function at a natural cutoff. -/
theorem finiteVonMangoldtSum_eq_chebyshevPsi (N : ℕ) :
    finitePrimeWeightSum (fun n => ArithmeticFunction.vonMangoldt n) N =
      Chebyshev.psi (N : ℝ) := by
  unfold finitePrimeWeightSum
  rw [Nat.range_succ_eq_Icc_zero, Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]

/-- Mathlib's real-variable Abel summation formula for the exact von-Mangoldt
weights and the literal Chebyshev.psi, on a finite interval. -/
theorem literalPrimeAbelInterval
    (f : ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
      f (n : ℝ) * ArithmeticFunction.vonMangoldt n) =
      f b * Chebyshev.psi b - f a * Chebyshev.psi a -
        ∫ t in Set.Ioc a b, deriv f t * Chebyshev.psi t := by
  simpa only [Chebyshev.psi_eq_sum_Icc] using
    (sum_mul_eq_sub_sub_integral_mul
      (c := fun n => ArithmeticFunction.vonMangoldt n)
      (f := f) ha hab hdiff hint)

/-- Asymptotic strong PNT on the actual psi yields some explicit envelope
constants and threshold. The Big-O statement is a visible assumption. -/
theorem strongPNTExplicitBound_of_bigO
    (c : ℝ) (hc : 0 < c)
    (hBigO : Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ => x * strongPNTDecay c x)) :
    Nonempty StrongPNTExplicitBound := by
  obtain ⟨K, hK, hEventually⟩ :=
    (Asymptotics.isBigO_iff').mp hBigO
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hEventually
  refine ⟨{
    amplitude := K
    rate := c
    start := max 1 X₀
    amplitude_nonneg := hK.le
    rate_pos := hc
    start_ge_one := le_max_left _ _
    error_bound := ?_
  }⟩
  intro x hx
  have hX₀x : X₀ ≤ x := (le_max_right 1 X₀).trans hx
  have h1x : (1 : ℝ) ≤ x := (le_max_left 1 X₀).trans hx
  have hfactor : 0 ≤ x * strongPNTDecay c x :=
    mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) h1x)
      (strongPNTDecay_pos c x).le
  have h := hX₀ x hX₀x
  simpa only [Real.norm_eq_abs, abs_of_nonneg hfactor, mul_assoc] using h

/-- The formal StrongPNT statement in the public PNT project uses precisely
Chebyshev.psi and the real half-power model. It remains a visible premise
until compiled with matching source and dependencies. -/
theorem strongPNTExplicitBound_of_literatureHypothesis
    (hPNT : ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsBigO Filter.atTop
        (fun x : ℝ => Chebyshev.psi x - x)
        (fun x : ℝ =>
          x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) :
    Nonempty StrongPNTExplicitBound := by
  rcases hPNT with ⟨c, hc, hBigO⟩
  have hmodel :
      (fun x : ℝ =>
        x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) =
      (fun x : ℝ => x * strongPNTDecay c x) := by
    funext x
    simp only [strongPNTDecay, Real.sqrt_eq_rpow]
  have hBigO' : Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ => x * strongPNTDecay c x) := by
    simpa only [hmodel] using hBigO
  exact strongPNTExplicitBound_of_bigO c hc hBigO'


end SmollReemanian
