import SmollReemanian.StrongPNTConePrefix
import Mathlib.Tactic.Linarith

/-!
# Degree-indexed finite-zero schedules

A single finite canonical-node set gives one geometric moment enclosure.  For
uniform asymptotic certification it is more natural to allow the finite set to
grow with the moment degree.  The W9 cone then supplies, without any additional
proof field, the two certified channels

    approximation N - residual N ^ (N+1) ≤ actualNormalizedMoment N
    actualNormalizedMoment N ≤ approximation N + residual N ^ (N+1).

This file packages that degree-indexed enclosure and connects it to the already
verified Strong-PNT telescoping margin criterion.  The schedule is semantic
infinite data at this stage; a later raw certificate must encode a finite rule
or verified zero-height procedure that generates it.

No local Lean or Lake execution was performed.  External CI is the compiler
and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace SmollReemanian

open RH_HilbertLimit

/-- One finite canonical-node set for every moment degree. -/
structure StrongPNTConeSchedule where
  included : ℕ → Finset ActualPairIndex

namespace StrongPNTConeSchedule

/-- W9-cone residual budget at one scheduled degree. -/
def residual (D : StrongPNTConeSchedule) (N : ℕ) : ℝ :=
  coneResidualBound (D.included N)

/-- Finite canonical power-sum approximation at one scheduled degree. -/
def approximation (D : StrongPNTConeSchedule) (N : ℕ) : ℝ :=
  (coneMomentEnclosure (D.included N)).approximation N

/-- Automatic geometric tail radius at moment degree `N`. -/
def error (D : StrongPNTConeSchedule) (N : ℕ) : ℝ :=
  D.residual N ^ (N + 1)

/-- Lower certified moment channel. -/
def lower (D : StrongPNTConeSchedule) (N : ℕ) : ℝ :=
  D.approximation N - D.error N

/-- Upper certified moment channel. -/
def upper (D : StrongPNTConeSchedule) (N : ℕ) : ℝ :=
  D.approximation N + D.error N

/-- Every scheduled residual is nonnegative. -/
theorem residual_nonneg (D : StrongPNTConeSchedule) (N : ℕ) :
    0 ≤ D.residual N :=
  coneResidualBound_nonneg (D.included N)

/-- Every automatic geometric error radius is nonnegative. -/
theorem error_nonneg (D : StrongPNTConeSchedule) (N : ℕ) :
    0 ≤ D.error N :=
  pow_nonneg (D.residual_nonneg N) (N + 1)

/-- The scheduled finite node set encloses the literal actual moment. -/
theorem encloses_actual_moment (D : StrongPNTConeSchedule) (N : ℕ) :
    |actualNormalizedMoment N - D.approximation N| ≤ D.error N := by
  exact coneMomentEnclosure_error (D.included N) N

/-- The scheduled lower channel lies below the literal actual moment. -/
theorem lower_le_actualMoment (D : StrongPNTConeSchedule) (N : ℕ) :
    D.lower N ≤ actualNormalizedMoment N := by
  have h := abs_le.mp (D.encloses_actual_moment N)
  unfold lower
  linarith

/-- The literal actual moment lies below the scheduled upper channel. -/
theorem actualMoment_le_upper (D : StrongPNTConeSchedule) (N : ℕ) :
    actualNormalizedMoment N ≤ D.upper N := by
  have h := abs_le.mp (D.encloses_actual_moment N)
  unfold upper
  linarith

/-- The degree-indexed finite-zero schedule canonically constructs the semantic
Strong-PNT moment enclosure expected by the window harness. -/
def toMomentEnclosure (D : StrongPNTConeSchedule) :
    StrongPNTMomentEnclosure where
  approximation := D.approximation
  error := D.error
  error_nonneg := D.error_nonneg
  encloses_actual_moment := D.encloses_actual_moment

/-- The two explicit schedule channels are exactly the interval supplied by the
constructed semantic enclosure. -/
theorem lower_eq_enclosure_lower (D : StrongPNTConeSchedule) (N : ℕ) :
    D.lower N = D.toMomentEnclosure.approximation N -
      D.toMomentEnclosure.error N := rfl

theorem upper_eq_enclosure_upper (D : StrongPNTConeSchedule) (N : ℕ) :
    D.upper N = D.toMomentEnclosure.approximation N +
      D.toMomentEnclosure.error N := rfl

/-- Quantitative telescoping margin recurrence for the scheduled enclosure. -/
def TelescopingContraction
    (D : StrongPNTConeSchedule) (A : ℝ) : Prop :=
  StrongPNTTelescopingContraction D.toMomentEnclosure 10 A

/-- A scheduled finite-zero enclosure satisfying the quantitative recurrence
closes literal native RH. -/
theorem nativeRH_of_telescoping
    (D : StrongPNTConeSchedule) (A : ℝ)
    (hcontract : D.TelescopingContraction A) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTTelescopingFromTen D.toMomentEnclosure A hcontract

/-- Nonrecursive alternative: every scheduled post-W9 interval fits its exact
quadratic Bernstein window. -/
def AllWindowFits (D : StrongPNTConeSchedule) : Prop :=
  StrongPNTAllWindowFits D.toMomentEnclosure

/-- All scheduled post-W9 fits also close literal native RH. -/
theorem nativeRH_of_allWindowFits
    (D : StrongPNTConeSchedule) (hfits : D.AllWindowFits) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTAllWindowFits D.toMomentEnclosure hfits

end StrongPNTConeSchedule

end SmollReemanian
