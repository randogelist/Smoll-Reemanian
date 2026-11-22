import W9Certificate.Forward.CheckedArithmetic

/-!
# Finite generator expressions and kernel-generated actual flux goals

The certificate stores a finite rational expression in the row and column
indices. The kernel substitutes that expression into the anchored flux
`H(n,j) = (n-8) * g(n,j)` and generates the current premises and next-row
goals. Thus the arithmetic layer can reason about the chosen generator while
the actual semantic target remains fixed by the kernel.

No generated goal is proved nonnegative here.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate.Forward

open RH_HilbertLimit

/-- Finite rational arithmetic syntax for an auxiliary flux generator. -/
inductive GeneratorExpr where
  | const (q : ℚ)
  | row
  | col
  | add (a b : GeneratorExpr)
  | sub (a b : GeneratorExpr)
  | mul (a b : GeneratorExpr)
  deriving DecidableEq, Repr

namespace GeneratorExpr

/-- Real evaluation before restricting the inputs to natural indices. -/
def evalReal : GeneratorExpr → ℝ → ℝ → ℝ
  | .const q, _, _ => (q : ℝ)
  | .row, n, _ => n
  | .col, _, j => j
  | .add a b, n, j => a.evalReal n j + b.evalReal n j
  | .sub a b, n, j => a.evalReal n j - b.evalReal n j
  | .mul a b, n, j => a.evalReal n j * b.evalReal n j

/-- Evaluation on natural row and column indices. -/
def evalNat (g : GeneratorExpr) (n j : ℕ) : ℝ :=
  g.evalReal (n : ℝ) (j : ℝ)

/-- Substitute two fixed expressions for the generator's row and column. -/
def toFixed (g : GeneratorExpr) (row col : FixedExpr) : FixedExpr :=
  match g with
  | .const q => .const q
  | .row => row
  | .col => col
  | .add a b => .add (a.toFixed row col) (b.toFixed row col)
  | .sub a b => .sub (a.toFixed row col) (b.toFixed row col)
  | .mul a b => .mul (a.toFixed row col) (b.toFixed row col)

/-- Substitution commutes with actual evaluation. -/
theorem toFixed_eval
    (g : GeneratorExpr) (row col : FixedExpr)
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (g.toFixed row col).eval K H n j =
      g.evalReal (row.eval K H n j) (col.eval K H n j) := by
  induction g with
  | const q => rfl
  | row => rfl
  | col => rfl
  | add a b iha ihb =>
      simp only [toFixed, FixedExpr.eval, evalReal, iha, ihb]
  | sub a b iha ihb =>
      simp only [toFixed, FixedExpr.eval, evalReal, iha, ihb]
  | mul a b iha ihb =>
      simp only [toFixed, FixedExpr.eval, evalReal, iha, ihb]

end GeneratorExpr

/-- Row and column atoms used while evaluating a generated expression. -/
def indexRow : FixedExpr := .atom .rowCast

def indexCol : FixedExpr := .atom .colCast

/-- Substitute a generator at a symbolic row and column and anchor it at eight. -/
def anchoredGeneratorAt
    (g : GeneratorExpr) (row col : FixedExpr) : FixedExpr :=
  .mul (.sub row (.const 8)) (g.toFixed row col)

/-- The actual flux associated to the finite generator. -/
def generatorFlux (g : GeneratorExpr) : ℕ → ℕ → ℝ :=
  anchoredFlux g.evalNat

/-- Symbolic current-row and next-row flux values. -/
def currentFluxExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g indexRow indexCol

def currentFluxSuccExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g indexRow (.add indexCol (.const 1))

def nextFluxExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g (.add indexRow (.const 1)) indexCol

def nextFluxSuccExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g (.add indexRow (.const 1)) (.add indexCol (.const 1))

/-- Symbolic boundary flux values. -/
def currentBoundaryLeftExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g indexRow (.const 0)

def currentBoundaryRightExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g indexRow (.add indexRow (.const 1))

def nextBoundaryLeftExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g (.add indexRow (.const 1)) (.const 0)

def nextBoundaryRightExpr (g : GeneratorExpr) : FixedExpr :=
  anchoredGeneratorAt g (.add indexRow (.const 1)) (.add indexRow (.const 2))

/-- The symbolic generator expressions denote the actual anchored flux. -/
theorem currentFluxExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (currentFluxExpr g).eval K H n j = generatorFlux g n j := by
  simp [currentFluxExpr, anchoredGeneratorAt, indexRow, indexCol,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval]

theorem currentFluxSuccExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (currentFluxSuccExpr g).eval K H n j = generatorFlux g n (j + 1) := by
  simp [currentFluxSuccExpr, anchoredGeneratorAt, indexRow, indexCol,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval, Nat.cast_add]

theorem nextFluxExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (nextFluxExpr g).eval K H n j = generatorFlux g (n + 1) j := by
  simp [nextFluxExpr, anchoredGeneratorAt, indexRow, indexCol,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval, Nat.cast_add]

theorem nextFluxSuccExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (nextFluxSuccExpr g).eval K H n j = generatorFlux g (n + 1) (j + 1) := by
  simp [nextFluxSuccExpr, anchoredGeneratorAt, indexRow, indexCol,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval, Nat.cast_add]

theorem currentBoundaryLeftExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (currentBoundaryLeftExpr g).eval K H n j = generatorFlux g n 0 := by
  simp [currentBoundaryLeftExpr, anchoredGeneratorAt, indexRow,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval]

theorem currentBoundaryRightExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (currentBoundaryRightExpr g).eval K H n j = generatorFlux g n (n + 1) := by
  simp [currentBoundaryRightExpr, anchoredGeneratorAt, indexRow,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval, Nat.cast_add]

theorem nextBoundaryLeftExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (nextBoundaryLeftExpr g).eval K H n j = generatorFlux g (n + 1) 0 := by
  simp [nextBoundaryLeftExpr, anchoredGeneratorAt, indexRow,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval, Nat.cast_add]

theorem nextBoundaryRightExpr_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (nextBoundaryRightExpr g).eval K H n j = generatorFlux g (n + 1) (n + 2) := by
  simp [nextBoundaryRightExpr, anchoredGeneratorAt, indexRow,
    GeneratorExpr.toFixed_eval, GeneratorExpr.evalNat, generatorFlux,
    anchoredFlux, FixedExpr.eval, FixedAtom.eval, Nat.cast_add]

/-- Kernel-generated current-row premises for the chosen finite generator. -/
def generatedCurrentLocalPremise (g : GeneratorExpr) : FixedExpr :=
  .sub
    (.add
      (.mul (.atom .coefficient) (.atom .currentWeightAbs))
      (.sub (currentFluxSuccExpr g) (currentFluxExpr g)))
    (.atom .currentDefect)

def generatedCurrentBoundaryPremise (g : GeneratorExpr) : FixedExpr :=
  .sub (currentBoundaryLeftExpr g) (currentBoundaryRightExpr g)

/-- Kernel-generated next-row goals for the chosen finite generator. -/
def generatedLocalGoal (g : GeneratorExpr) : FixedExpr :=
  .sub
    (.add
      (.mul (.atom .coefficient) (.atom .nextWeightAbs))
      (.sub (nextFluxSuccExpr g) (nextFluxExpr g)))
    (.atom .nextDefect)

def generatedBoundaryGoal (g : GeneratorExpr) : FixedExpr :=
  .sub (nextBoundaryLeftExpr g) (nextBoundaryRightExpr g)

/-- Evaluation identities connecting the generated syntax to the actual flux. -/
theorem generatedCurrentLocalPremise_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (generatedCurrentLocalPremise g).eval K H n j =
      (K : ℝ) * |actualWeight n j| +
        (generatorFlux g n (j + 1) - generatorFlux g n j) -
          cancellationDefect actualNormalizedMoment n j := by
  simp [generatedCurrentLocalPremise, FixedExpr.eval, FixedAtom.eval,
    currentFluxExpr_eval, currentFluxSuccExpr_eval]

theorem generatedCurrentBoundaryPremise_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (generatedCurrentBoundaryPremise g).eval K H n j =
      generatorFlux g n 0 - generatorFlux g n (n + 1) := by
  simp [generatedCurrentBoundaryPremise, FixedExpr.eval,
    currentBoundaryLeftExpr_eval, currentBoundaryRightExpr_eval]

theorem generatedLocalGoal_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (generatedLocalGoal g).eval K H n j =
      actualNextLocalSlack K (generatorFlux g) n j := by
  simp [generatedLocalGoal, actualNextLocalSlack, FixedExpr.eval,
    FixedAtom.eval, nextFluxExpr_eval, nextFluxSuccExpr_eval]

theorem generatedBoundaryGoal_eval
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    (generatedBoundaryGoal g).eval K H n j =
      actualNextBoundarySlack (generatorFlux g) n := by
  simp [generatedBoundaryGoal, actualNextBoundarySlack, FixedExpr.eval,
    nextBoundaryLeftExpr_eval, nextBoundaryRightExpr_eval]

/-- Generated current premises are exactly the current good-row assumptions. -/
theorem generatedCurrentLocalPremise_nonneg_iff
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    0 ≤ (generatedCurrentLocalPremise g).eval K H n j ↔
      cancellationDefect actualNormalizedMoment n j ≤
        (K : ℝ) * |actualWeight n j| +
          (generatorFlux g n (j + 1) - generatorFlux g n j) := by
  rw [generatedCurrentLocalPremise_eval]
  exact sub_nonneg

theorem generatedCurrentBoundaryPremise_nonneg_iff
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    0 ≤ (generatedCurrentBoundaryPremise g).eval K H n j ↔
      generatorFlux g n (n + 1) ≤ generatorFlux g n 0 := by
  rw [generatedCurrentBoundaryPremise_eval]
  exact sub_nonneg

/-- Generated next goals are exactly the next good-row assumptions. -/
theorem generatedLocalGoal_nonneg_iff
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    0 ≤ (generatedLocalGoal g).eval K H n j ↔
      cancellationDefect actualNormalizedMoment (n + 1) j ≤
        (K : ℝ) * |actualWeight (n + 1) j| +
          (generatorFlux g (n + 1) (j + 1) - generatorFlux g (n + 1) j) := by
  rw [generatedLocalGoal_eval]
  exact sub_nonneg

theorem generatedBoundaryGoal_nonneg_iff
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    0 ≤ (generatedBoundaryGoal g).eval K H n j ↔
      generatorFlux g (n + 1) (n + 2) ≤ generatorFlux g (n + 1) 0 := by
  rw [generatedBoundaryGoal_eval]
  exact sub_nonneg

/-- Generated next goals are exactly the next `FluxGood` row for the represented flux. -/
theorem fluxGood_succ_iff_generatedGeneratorGoals
    (g : GeneratorExpr) (K : ℕ) (H : ℕ → ℕ → ℝ) (n : ℕ) :
    FluxGood K (generatorFlux g) (n + 1) ↔
      (∀ j : ℕ, j ≤ n + 1 →
        0 ≤ (generatedLocalGoal g).eval K H n j) ∧
      0 ≤ (generatedBoundaryGoal g).eval K H n 0 := by
  constructor
  · intro hgood
    constructor
    · intro j hj
      exact (generatedLocalGoal_nonneg_iff g K H n j).2 (hgood.1 j hj)
    · exact (generatedBoundaryGoal_nonneg_iff g K H n 0).2 hgood.2
  · rintro ⟨hlocal, hboundary⟩
    constructor
    · intro j hj
      exact (generatedLocalGoal_nonneg_iff g K H n j).1 (hlocal j hj)
    · exact (generatedBoundaryGoal_nonneg_iff g K H n 0).1 hboundary

/-- Region selection remains fixed by the checked indices. -/
def generatedGoalFor (g : GeneratorExpr) : GoalRegion → FixedExpr
  | .left => generatedLocalGoal g
  | .interior => generatedLocalGoal g
  | .right => generatedLocalGoal g
  | .boundary => generatedBoundaryGoal g

@[simp] theorem generatedGoalFor_localRegion
    (g : GeneratorExpr) (n j : ℕ) :
    generatedGoalFor g (localRegion n j) = generatedLocalGoal g := by
  by_cases hzero : j = 0
  · simp [localRegion, hzero, generatedGoalFor]
  · by_cases hright : j = n + 1
    · simp [localRegion, hzero, hright, generatedGoalFor]
    · simp [localRegion, hzero, hright, generatedGoalFor]

@[simp] theorem generatedGoalFor_boundary (g : GeneratorExpr) :
    generatedGoalFor g .boundary = generatedBoundaryGoal g := rfl

end W9Certificate.Forward
