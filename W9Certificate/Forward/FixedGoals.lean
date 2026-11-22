import W9Certificate.Forward.CutoffEightFlux

/-!
# Kernel-generated goals for the actual flux successor

A future finite certificate may supply arithmetic derivations, but it must not
supply an arbitrary target expression. This module fixes the atom meanings and
generates the local and boundary goals required for the next actual Bernstein
row. Nonnegativity of all generated goals is exactly the next `FluxGood` row.

The row and column atoms are included for later substitution of finite flux
generator expressions. No generated goal is proved nonnegative here.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate.Forward

open RH_HilbertLimit

/-- Fixed semantic atoms. Their interpretation is determined by the kernel,
not by finite witness data. -/
inductive FixedAtom where
  | coefficient
  | currentWeightAbs
  | currentDefect
  | rowCast
  | colCast
  | nextWeightAbs
  | nextFlux
  | nextFluxSucc
  | nextDefect
  | boundaryLeft
  | boundaryRight
  deriving DecidableEq, Repr

namespace FixedAtom

/-- Actual interpretation at the transition from row `n` to row `n+1`. -/
def eval (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) : FixedAtom → ℝ
  | .coefficient => (K : ℝ)
  | .currentWeightAbs => |actualWeight n j|
  | .currentDefect => cancellationDefect actualNormalizedMoment n j
  | .rowCast => (n : ℝ)
  | .colCast => (j : ℝ)
  | .nextWeightAbs => |actualWeight (n + 1) j|
  | .nextFlux => H (n + 1) j
  | .nextFluxSucc => H (n + 1) (j + 1)
  | .nextDefect => cancellationDefect actualNormalizedMoment (n + 1) j
  | .boundaryLeft => H (n + 1) 0
  | .boundaryRight => H (n + 1) (n + 2)

end FixedAtom

/-- Finite arithmetic syntax over the fixed actual atoms. -/
inductive FixedExpr where
  | const (q : ℚ)
  | atom (a : FixedAtom)
  | add (a b : FixedExpr)
  | sub (a b : FixedExpr)
  | mul (a b : FixedExpr)
  deriving DecidableEq, Repr

namespace FixedExpr

/-- Actual evaluation of one fixed expression. -/
def eval (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) : FixedExpr → ℝ
  | .const q => (q : ℝ)
  | .atom a => a.eval K H n j
  | .add a b => a.eval K H n j + b.eval K H n j
  | .sub a b => a.eval K H n j - b.eval K H n j
  | .mul a b => a.eval K H n j * b.eval K H n j

end FixedExpr

/-- The generated local slack expression. -/
def localGoal : FixedExpr :=
  .sub
    (.add
      (.mul (.atom .coefficient) (.atom .nextWeightAbs))
      (.sub (.atom .nextFluxSucc) (.atom .nextFlux)))
    (.atom .nextDefect)

/-- The generated boundary slack expression. -/
def boundaryGoal : FixedExpr :=
  .sub (.atom .boundaryLeft) (.atom .boundaryRight)

/-- The actual local slack whose nonnegativity is required at row `n+1`. -/
def actualNextLocalSlack
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) : ℝ :=
  (K : ℝ) * |actualWeight (n + 1) j| +
    (H (n + 1) (j + 1) - H (n + 1) j) -
      cancellationDefect actualNormalizedMoment (n + 1) j

/-- The actual boundary slack whose nonnegativity closes the telescope. -/
def actualNextBoundarySlack
    (H : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  H (n + 1) 0 - H (n + 1) (n + 2)

/-- The generated local goal denotes the required actual local slack exactly. -/
theorem localGoal_eval
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    localGoal.eval K H n j = actualNextLocalSlack K H n j := by
  rfl

/-- The generated boundary goal denotes the required actual boundary slack exactly. -/
theorem boundaryGoal_eval
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    boundaryGoal.eval K H n j = actualNextBoundarySlack H n := by
  rfl

/-- Local goal nonnegativity is exactly the next-row defect inequality. -/
theorem localGoal_nonneg_iff
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    0 ≤ localGoal.eval K H n j ↔
      cancellationDefect actualNormalizedMoment (n + 1) j ≤
        (K : ℝ) * |actualWeight (n + 1) j| +
          (H (n + 1) (j + 1) - H (n + 1) j) := by
  rw [localGoal_eval]
  exact sub_nonneg

/-- Boundary goal nonnegativity is exactly the telescope boundary condition. -/
theorem boundaryGoal_nonneg_iff
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    0 ≤ boundaryGoal.eval K H n j ↔ H (n + 1) (n + 2) ≤ H (n + 1) 0 := by
  rw [boundaryGoal_eval]
  exact sub_nonneg

/-- The kernel-generated goals are exactly the whole next-row `FluxGood`
predicate. No witness-supplied goal or interpretation function occurs. -/
theorem fluxGood_succ_iff_generatedGoals
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n : ℕ) :
    FluxGood K H (n + 1) ↔
      (∀ j : ℕ, j ≤ n + 1 → 0 ≤ localGoal.eval K H n j) ∧
      0 ≤ boundaryGoal.eval K H n 0 := by
  constructor
  · intro hgood
    constructor
    · intro j hj
      exact (localGoal_nonneg_iff K H n j).2 (hgood.1 j hj)
    · exact (boundaryGoal_nonneg_iff K H n 0).2 hgood.2
  · rintro ⟨hlocal, hboundary⟩
    constructor
    · intro j hj
      exact (localGoal_nonneg_iff K H n j).1 (hlocal j hj)
    · exact (boundaryGoal_nonneg_iff K H n 0).1 hboundary

/-- A small fixed branch tag for later arithmetic certificates. -/
inductive GoalRegion where
  | left
  | interior
  | right
  | boundary
  deriving DecidableEq, Repr

/-- Region selection is fixed by the checked indices. -/
def localRegion (n j : ℕ) : GoalRegion :=
  if j = 0 then .left else if j = n + 1 then .right else .interior

/-- Every local branch receives the same generated local goal; only the fixed
actual valuation changes with the indices. -/
def generatedGoal : GoalRegion → FixedExpr
  | .left => localGoal
  | .interior => localGoal
  | .right => localGoal
  | .boundary => boundaryGoal

@[simp] theorem generatedGoal_localRegion (n j : ℕ) :
    generatedGoal (localRegion n j) = localGoal := by
  by_cases hzero : j = 0
  · simp [localRegion, hzero, generatedGoal]
  · by_cases hright : j = n + 1
    · simp [localRegion, hzero, hright, generatedGoal]
    · simp [localRegion, hzero, hright, generatedGoal]

@[simp] theorem generatedGoal_boundary :
    generatedGoal .boundary = boundaryGoal := rfl

end W9Certificate.Forward
