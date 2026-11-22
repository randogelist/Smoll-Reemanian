import SmollReemanian.StrongPNTGeometricBinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Direct finite-zero evaluation of nominal Bernstein rows

The normalized actual-xi finite spectral approximation is a sum of
real parts of powers of the actual canonical nodes. Applying the
Bernstein transform to that *finite* sum is exactly equivalent to
directly evaluating the spectral Bernstein polynomial at each node.

This avoids taking large alternating differences of independently
rounded moments when constructing future rational interval input.

No zero certificate, interval enclosure or cofinal near-one
nominal variation theorem is constructed in this module.
External matched CI alone is authorized to check Lean and axioms.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- The real part of one complex power sequence has the exact
single-node spectral Bernstein transform. -/
theorem bernsteinWeight_rePower_eq_spectralTerm_re
    (z : ℂ) (N j : ℕ) :
    bernsteinWeight (fun n => (z ^ (n + 1)).re) N j =
      (spectralTerm N j z).re := by
  have hbin :
      (1 - z) ^ (N - j) =
        ∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℂ) ^ r * (Nat.choose (N - j) r : ℂ) * z ^ r := by
    calc
      (1 - z) ^ (N - j) = (-z + 1) ^ (N - j) := by ring
      _ = ∑ r ∈ Finset.range (N - j + 1),
          (-z) ^ r * (1 : ℂ) ^ (N - j - r) *
            (Nat.choose (N - j) r : ℂ) := by
            rw [add_pow]
      _ = ∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℂ) ^ r * (Nat.choose (N - j) r : ℂ) * z ^ r := by
        apply Finset.sum_congr rfl
        intro r hr
        have hz : -z = (-1 : ℂ) * z := by ring
        rw [hz, mul_pow]
        simp only [one_pow, mul_one]
        ring
  have hcomplex :
      spectralTerm N j z =
        ∑ r ∈ Finset.range (N - j + 1),
          (Nat.choose N j : ℂ) * (-1 : ℂ) ^ r *
            (Nat.choose (N - j) r : ℂ) * z ^ (j + r + 1) := by
    unfold spectralTerm
    rw [hbin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show j + r + 1 = (j + 1) + r by omega, pow_add]
    ring
  have hneg (r : ℕ) :
      (-1 : ℂ) ^ r = (((-1 : ℝ) ^ r) : ℂ) := by
    simpa using (Complex.ofReal_pow (-1 : ℝ) r).symm
  have hreal :
      (spectralTerm N j z).re =
        ∑ r ∈ Finset.range (N - j + 1),
          (Nat.choose N j : ℝ) * (-1 : ℝ) ^ r *
            (Nat.choose (N - j) r : ℝ) * (z ^ (j + r + 1)).re := by
    rw [hcomplex, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hneg r]
    have hscalar :
        (Nat.choose N j : ℂ) * (((-1 : ℝ) ^ r) : ℂ) *
            (Nat.choose (N - j) r : ℂ) =
          (((Nat.choose N j : ℝ) * (-1 : ℝ) ^ r *
            (Nat.choose (N - j) r : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    calc
      ((Nat.choose N j : ℂ) * (((-1 : ℝ) ^ r) : ℂ) *
          (Nat.choose (N - j) r : ℂ) * z ^ (j + r + 1)).re =
        ((((Nat.choose N j : ℝ) * (-1 : ℝ) ^ r *
          (Nat.choose (N - j) r : ℝ) : ℝ) : ℂ) *
            z ^ (j + r + 1)).re := by rw [hscalar]
      _ = (Nat.choose N j : ℝ) * (-1 : ℝ) ^ r *
            (Nat.choose (N - j) r : ℝ) *
              (z ^ (j + r + 1)).re := by
        simp
  unfold bernsteinWeight
  rw [Finset.mul_sum]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hreal.symm

/-- A finite sum of real moment sequences commutes with the
linear finite Bernstein transform exactly. -/
theorem bernsteinWeight_sum_momentSequences
    {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (N j : ℕ) :
    bernsteinWeight (fun n => ∑ i ∈ s, f i n) N j =
      ∑ i ∈ s, bernsteinWeight (f i) N j := by
  unfold bernsteinWeight
  calc
    (Nat.choose N j : ℝ) *
      ∑ r ∈ Finset.range (N - j + 1),
        (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
          (∑ i ∈ s, f i (j + r)) =
      (Nat.choose N j : ℝ) *
        ∑ r ∈ Finset.range (N - j + 1),
          ∑ i ∈ s,
            (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
              f i (j + r) := by
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mul_sum]
    _ = (Nat.choose N j : ℝ) *
        ∑ i ∈ s, ∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            f i (j + r) := by
        rw [Finset.sum_comm]
    _ = ∑ i ∈ s, (Nat.choose N j : ℝ) *
        ∑ r ∈ Finset.range (N - j + 1),
          (-1 : ℝ) ^ r * (Nat.choose (N - j) r : ℝ) *
            f i (j + r) := by
        rw [Finset.mul_sum]

/-- The true finite canonical zero-prefix Bernstein row equals a
finite sum of directly evaluated complex Bernstein spectral terms. -/
theorem coneFiniteSpectralRow_eq_directTerms
    (s : Finset ActualPairIndex) (N j : ℕ) :
    bernsteinWeight (coneMomentEnclosure s).approximation N j =
      ∑ i ∈ s, (spectralTerm N j (canonicalNode i)).re := by
  have happrox :
      (coneMomentEnclosure s).approximation =
        fun n => ∑ i ∈ s, (canonicalNode i ^ (n + 1)).re := by
    funext n
    simp [coneMomentEnclosure, coneSpectralTailData,
      StrongPNTSpectralTailData.toMomentEnclosure,
      StrongPNTSpectralTailData.approximation, Complex.re_sum]
  rw [happrox, bernsteinWeight_sum_momentSequences]
  apply Finset.sum_congr rfl
  intro i hi
  exact bernsteinWeight_rePower_eq_spectralTerm_re (canonicalNode i) N j

end SmollReemanian
