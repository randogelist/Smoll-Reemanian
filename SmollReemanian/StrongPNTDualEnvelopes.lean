import SmollReemanian.StrongPNTConeSchedule
import Mathlib.Tactic.Linarith

/-!
# Monotone dual Strong-PNT moment envelopes

For each finite collection of actual canonical spectral prefixes, combine
all valid lower bounds by max and all valid upper bounds by min.

The resulting two channels tighten monotonically when new finite prefixes
are added. This construction does not assume RH and introduces no analytic
hypothesis: each elementary enclosure comes from the separately established
W9 cone/spectral-tail theorem.

This is semantic finite-list data, NOT yet a terminating numeric certificate:
the included elements are actual canonical zero indices. A separate
effective zero/prime enclosure and a uniform Bernstein-window fit remain open.

Local Lean/Lake execution is forbidden. External matched CI is the verifier.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- Lower bound supplied by a single finite canonical-node prefix. -/
def coneMomentLowerBound (s : Finset ActualPairIndex) (N : ℕ) : ℝ :=
  (coneMomentEnclosure s).approximation N -
    coneResidualBound s ^ (N + 1)

/-- Upper bound supplied by the same finite canonical-node prefix. -/
def coneMomentUpperBound (s : Finset ActualPairIndex) (N : ℕ) : ℝ :=
  (coneMomentEnclosure s).approximation N +
    coneResidualBound s ^ (N + 1)

/-- The lower spectral channel bounds the unchanged actual xi moment. -/
theorem coneMomentLowerBound_le_actual (s : Finset ActualPairIndex) (N : ℕ) :
    coneMomentLowerBound s N ≤ actualNormalizedMoment N := by
  have h := (abs_le.mp (coneMomentEnclosure_error s N)).1
  change (coneMomentEnclosure s).approximation N -
    coneResidualBound s ^ (N + 1) ≤ actualNormalizedMoment N
  linarith

/-- The upper spectral channel bounds the unchanged actual xi moment. -/
theorem actual_le_coneMomentUpperBound (s : Finset ActualPairIndex) (N : ℕ) :
    actualNormalizedMoment N ≤ coneMomentUpperBound s N := by
  have h := (abs_le.mp (coneMomentEnclosure_error s N)).2
  change actualNormalizedMoment N ≤
    (coneMomentEnclosure s).approximation N + coneResidualBound s ^ (N + 1)
  linarith

/-- The pointwise maximum of finitely many spectral lower bounds. The empty
list uses the valid bound from the empty spectral prefix. -/
def dualMomentLower : List (Finset ActualPairIndex) → ℕ → ℝ
  | [], N => coneMomentLowerBound ∅ N
  | s :: ss, N => max (coneMomentLowerBound s N) (dualMomentLower ss N)

/-- The pointwise minimum of finitely many spectral upper bounds. -/
def dualMomentUpper : List (Finset ActualPairIndex) → ℕ → ℝ
  | [], N => coneMomentUpperBound ∅ N
  | s :: ss, N => min (coneMomentUpperBound s N) (dualMomentUpper ss N)

/-- Every finite lower-envelope value remains below the actual moment. -/
theorem dualMomentLower_le_actual
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ actualNormalizedMoment N := by
  induction snapshots with
  | nil =>
      exact coneMomentLowerBound_le_actual ∅ N
  | cons s ss ih =>
      change max (coneMomentLowerBound s N) (dualMomentLower ss N) ≤
        actualNormalizedMoment N
      exact max_le (coneMomentLowerBound_le_actual s N) ih

/-- Every finite upper-envelope value remains above the actual moment. -/
theorem actual_le_dualMomentUpper
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    actualNormalizedMoment N ≤ dualMomentUpper snapshots N := by
  induction snapshots with
  | nil =>
      exact actual_le_coneMomentUpperBound ∅ N
  | cons s ss ih =>
      change actualNormalizedMoment N ≤
        min (coneMomentUpperBound s N) (dualMomentUpper ss N)
      exact le_min (actual_le_coneMomentUpperBound s N) ih

/-- Adding a finite spectral snapshot can only raise the certified lower
bound, without any nesting requirement on the snapshots themselves. -/
theorem dualMomentLower_le_cons
    (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentLower snapshots N ≤ dualMomentLower (s :: snapshots) N := by
  change dualMomentLower snapshots N ≤
    max (coneMomentLowerBound s N) (dualMomentLower snapshots N)
  exact le_max_right _ _

/-- Adding a finite snapshot can only lower the certified upper bound. -/
theorem dualMomentUpper_cons_le
    (snapshots : List (Finset ActualPairIndex))
    (s : Finset ActualPairIndex) (N : ℕ) :
    dualMomentUpper (s :: snapshots) N ≤ dualMomentUpper snapshots N := by
  change min (coneMomentUpperBound s N) (dualMomentUpper snapshots N) ≤
    dualMomentUpper snapshots N
  exact min_le_right _ _

/-- The two finite channels never cross, because they bracket the same actual
moment independently of RH. -/
theorem dualMomentLower_le_dualMomentUpper
    (snapshots : List (Finset ActualPairIndex)) (N : ℕ) :
    dualMomentLower snapshots N ≤ dualMomentUpper snapshots N :=
  (dualMomentLower_le_actual snapshots N).trans
    (actual_le_dualMomentUpper snapshots N)

/-- A finite list of spectral snapshots canonically constructs the existing
two-sided Strong-PNT semantic enclosure interface. No supplied proof field. -/
def dualMomentEnclosure
    (snapshots : List (Finset ActualPairIndex)) :
    StrongPNTMomentEnclosure where
  approximation := fun N =>
    (dualMomentLower snapshots N + dualMomentUpper snapshots N) / 2
  error := fun N =>
    (dualMomentUpper snapshots N - dualMomentLower snapshots N) / 2
  error_nonneg := by
    intro N
    have h := dualMomentLower_le_dualMomentUpper snapshots N
    dsimp
    linarith
  encloses_actual_moment := by
    intro N
    have hlo := dualMomentLower_le_actual snapshots N
    have hhi := actual_le_dualMomentUpper snapshots N
    dsimp
    apply abs_le.mpr
    constructor <;> linarith

/-- Uniform post-W9 fits of the constructed dual enclosure close the native
RH endpoint. The universal fit is an explicit premise, never assumed away. -/
theorem nativeRH_of_dualMomentEnclosure_fits
    (snapshots : List (Finset ActualPairIndex))
    (hfits : StrongPNTAllWindowFits (dualMomentEnclosure snapshots)) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTAllWindowFits (dualMomentEnclosure snapshots) hfits

end SmollReemanian
