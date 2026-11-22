import SmollReemanian.StrongPNTPrimeAbelEnvelope
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact finite discrepancy-tail Abel formula for literal von-Mangoldt weights

The coefficient at n=0 is centered at zero; all positive n are centered at 1.
Thus the centered partial sums are EXACTLY Chebyshev.psi(n)-n.
Finite interval Abel summation produces a boundary term and first differences
of the weight. No strong-PNT statement is used to prove this identity.

The subsequent strong-PNT step is a conditional pointwise frozen-cutoff bound.
No infinite sum, xi-moment enclosure, or uniform RH proof is asserted here.
Local Lean/Lake execution is forbidden; authorized external CI only.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

/-- The literal von-Mangoldt coefficient centered at the integer mean
(0 at n=0, 1 at each n>0). -/
def primeCenteredCoefficient (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n -
    (if n = 0 then (0 : ℝ) else 1)

/-- The exact Chebyshev discrepancy at a natural cutoff. -/
def primeChebyshevDiscrepancy (N : ℕ) : ℝ :=
  Chebyshev.psi (N : ℝ) - (N : ℝ)

/-- Exactly N positive integers occur among 0,...,N. -/
theorem positiveUnitMassThrough (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      if n = 0 then (0 : ℝ) else 1) = (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp

/-- Exact centered summatory coefficients, with NO prime asymptotic input. -/
theorem primeCenteredPartialSum (N : ℕ) :
    finitePrimeWeightSum primeCenteredCoefficient N =
      primeChebyshevDiscrepancy N := by
  unfold finitePrimeWeightSum primeCenteredCoefficient primeChebyshevDiscrepancy
  rw [Finset.sum_sub_distrib, positiveUnitMassThrough]
  have hψ := finiteVonMangoldtSum_eq_chebyshevPsi N
  simpa only [finitePrimeWeightSum] using
    congrArg (fun t : ℝ => t - (N : ℝ)) hψ

/-- Discrete Chebyshev discrepancy advances by one centered prime weight. -/
theorem primeChebyshevDiscrepancy_succ (N : ℕ) :
    primeChebyshevDiscrepancy (N + 1) =
      primeChebyshevDiscrepancy N + primeCenteredCoefficient (N + 1) := by
  rw [← primeCenteredPartialSum (N + 1), ← primeCenteredPartialSum N]
  exact finitePrimeWeightSum_succ primeCenteredCoefficient N

/-- Exact finite interval tail identity with no asymptotics:
sum_{L<n≤M}(Λ(n)-1)f(n) equals the two Chebyshev boundary terms
plus the weighted discrete derivative of the Chebyshev discrepancy. -/
theorem finitePrimeCenteredAbelIoc
    (f : ℕ → ℝ) (L M : ℕ) (hLM : L ≤ M) :
    (∑ n ∈ Finset.Ioc L M,
      primeCenteredCoefficient n * f n) =
      primeChebyshevDiscrepancy M * f M -
      primeChebyshevDiscrepancy L * f L +
      ∑ n ∈ Finset.Ico L M,
        primeChebyshevDiscrepancy n * (f n - f (n + 1)) := by
  induction M, hLM using Nat.le_induction with
  | base => simp
  | succ M hLM ih =>
      rw [Finset.sum_Ioc_succ_top hLM,
        Finset.sum_Ico_succ_top hLM, ih,
        primeChebyshevDiscrepancy_succ]
      ring

/-- In a finite positive-index interval, the integer main term is exactly
the unweighted sum of f. -/
theorem finitePrimeWeightedErrorIoc
    (f : ℕ → ℝ) (L M : ℕ) (hLM : L ≤ M) :
    (∑ n ∈ Finset.Ioc L M,
      ArithmeticFunction.vonMangoldt n * f n) -
    (∑ n ∈ Finset.Ioc L M, f n) =
      primeChebyshevDiscrepancy M * f M -
      primeChebyshevDiscrepancy L * f L +
      ∑ n ∈ Finset.Ico L M,
        primeChebyshevDiscrepancy n * (f n - f (n + 1)) := by
  have hrewrite :
      (∑ n ∈ Finset.Ioc L M,
        ArithmeticFunction.vonMangoldt n * f n) -
      (∑ n ∈ Finset.Ioc L M, f n) =
        ∑ n ∈ Finset.Ioc L M,
          primeCenteredCoefficient n * f n := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have hlow : L < n := (Finset.mem_Ioc.mp hn).1
      omega
    simp [primeCenteredCoefficient, hn0]
    ring
  rw [hrewrite]
  exact finitePrimeCenteredAbelIoc f L M hLM

/-- Freeze the strong-PNT estimate at an arbitrary real cutoff for actual
natural Chebyshev discrepancies. The strong-PNT data remain a visible input. -/
theorem primeChebyshevDiscrepancy_le_frozen
    (D : StrongPNTExplicitBound) (X : ℝ) (N : ℕ)
    (hstart : D.start ≤ X) (hXN : X ≤ (N : ℝ)) :
    |primeChebyshevDiscrepancy N| ≤
      (D.amplitude * strongPNTDecay D.rate X) * (N : ℝ) := by
  exact D.error_le_frozen X (N : ℝ) hstart hXN

/-- An unconditional finite absolute-value bound following from the exact
Chebyshev discrepancy identity, for any real weight f. -/
theorem finitePrimeWeightedError_abs_le
    (f : ℕ → ℝ) (L M : ℕ) (hLM : L ≤ M) :
    |(∑ n ∈ Finset.Ioc L M,
       ArithmeticFunction.vonMangoldt n * f n) -
     (∑ n ∈ Finset.Ioc L M, f n)| ≤
      |primeChebyshevDiscrepancy M| * |f M| +
      |primeChebyshevDiscrepancy L| * |f L| +
      ∑ n ∈ Finset.Ico L M,
        |primeChebyshevDiscrepancy n| * |f n - f (n + 1)| := by
  have hsum :
      |∑ n ∈ Finset.Ico L M,
          primeChebyshevDiscrepancy n * (f n - f (n + 1))| ≤
        ∑ n ∈ Finset.Ico L M,
          |primeChebyshevDiscrepancy n| * |f n - f (n + 1)| := by
    calc
      _ ≤ ∑ n ∈ Finset.Ico L M,
          |primeChebyshevDiscrepancy n * (f n - f (n + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp only [abs_mul]
  rw [finitePrimeWeightedErrorIoc f L M hLM]
  calc
    |primeChebyshevDiscrepancy M * f M -
      primeChebyshevDiscrepancy L * f L +
      ∑ n ∈ Finset.Ico L M,
        primeChebyshevDiscrepancy n * (f n - f (n + 1))| ≤
        |primeChebyshevDiscrepancy M * f M -
          primeChebyshevDiscrepancy L * f L| +
        |∑ n ∈ Finset.Ico L M,
          primeChebyshevDiscrepancy n * (f n - f (n + 1))| :=
      abs_add_le _ _
    _ ≤ (|primeChebyshevDiscrepancy M * f M| +
          |primeChebyshevDiscrepancy L * f L|) +
        |∑ n ∈ Finset.Ico L M,
          primeChebyshevDiscrepancy n * (f n - f (n + 1))| :=
      add_le_add_left (abs_sub _ _) _
    _ ≤ |primeChebyshevDiscrepancy M| * |f M| +
        |primeChebyshevDiscrepancy L| * |f L| +
        ∑ n ∈ Finset.Ico L M,
          |primeChebyshevDiscrepancy n| * |f n - f (n + 1)| := by
      simpa only [abs_mul] using
        (add_le_add_right hsum
          (|primeChebyshevDiscrepancy M * f M| +
            |primeChebyshevDiscrepancy L * f L|))

/-- Quantitative strong-PNT Abel bound at every finite cutoff:
the PNT estimate is an EXPLICIT semantic premise, not checked finite data. -/
theorem finitePrimeWeightedError_le_strongPNT
    (D : StrongPNTExplicitBound) (X : ℝ)
    (L M : ℕ) (f : ℕ → ℝ)
    (hstart : D.start ≤ X) (hXL : X ≤ (L : ℝ))
    (hLM : L ≤ M) :
    |(∑ n ∈ Finset.Ioc L M,
       ArithmeticFunction.vonMangoldt n * f n) -
     (∑ n ∈ Finset.Ioc L M, f n)| ≤
      ((D.amplitude * strongPNTDecay D.rate X) * (M : ℝ)) * |f M| +
      ((D.amplitude * strongPNTDecay D.rate X) * (L : ℝ)) * |f L| +
      ∑ n ∈ Finset.Ico L M,
        ((D.amplitude * strongPNTDecay D.rate X) * (n : ℝ)) *
          |f n - f (n + 1)| := by
  have hR (n : ℕ) (hn : L ≤ n) :
      |primeChebyshevDiscrepancy n| ≤
        (D.amplitude * strongPNTDecay D.rate X) * (n : ℝ) := by
    have hx : X ≤ (n : ℝ) :=
      hXL.trans (Nat.cast_le.mpr hn)
    exact primeChebyshevDiscrepancy_le_frozen D X n hstart hx
  have hM :=
    mul_le_mul_of_nonneg_right
      (hR M hLM) (abs_nonneg (f M))
  have hL :=
    mul_le_mul_of_nonneg_right
      (hR L le_rfl) (abs_nonneg (f L))
  have hsum :
      (∑ n ∈ Finset.Ico L M,
         |primeChebyshevDiscrepancy n| * |f n - f (n + 1)|) ≤
      ∑ n ∈ Finset.Ico L M,
        ((D.amplitude * strongPNTDecay D.rate X) * (n : ℝ)) *
          |f n - f (n + 1)| := by
    apply Finset.sum_le_sum
    intro n hn
    have hnL : L ≤ n := (Finset.mem_Ico.mp hn).1
    exact mul_le_mul_of_nonneg_right
      (hR n hnL) (abs_nonneg (f n - f (n + 1)))
  exact (finitePrimeWeightedError_abs_le f L M hLM).trans
    (add_le_add (add_le_add hM hL) hsum)


end SmollReemanian
