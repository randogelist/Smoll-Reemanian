import W9Certificate.Forward.GeneratorGoals

/-!
# Guarded native premise registry for generated forward goals

Every opcode has a fixed expression for the selected finite generator and a
theorem proving its actual nonnegativity from explicit index guards and the
current `FluxGood` induction hypothesis. No witness may replace an opcode's
conclusion.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate.Forward

open RH_HilbertLimit

/-- Premises exposed to finite arithmetic certificates. -/
inductive PremiseCode where
  | coefficientNonnegative
  | currentLocal
  | currentBoundary
  | currentWeightAbsNonnegative
  | currentDefectNonnegative
  | nextWeightAbsNonnegative
  | nextDefectNonnegative
  deriving DecidableEq, Repr

namespace PremiseCode

/-- The fixed expression associated to each native opcode. -/
def expr (g : GeneratorExpr) : PremiseCode → FixedExpr
  | .coefficientNonnegative => .atom .coefficient
  | .currentLocal => generatedCurrentLocalPremise g
  | .currentBoundary => generatedCurrentBoundaryPremise g
  | .currentWeightAbsNonnegative => .atom .currentWeightAbs
  | .currentDefectNonnegative => .atom .currentDefect
  | .nextWeightAbsNonnegative => .atom .nextWeightAbs
  | .nextDefectNonnegative => .atom .nextDefect

/-- Explicit index side conditions. -/
def Guard : PremiseCode → ℕ → ℕ → Prop
  | .coefficientNonnegative, _, _ => True
  | .currentLocal, n, j => j ≤ n
  | .currentBoundary, _, _ => True
  | .currentWeightAbsNonnegative, _, _ => True
  | .currentDefectNonnegative, n, j => j ≤ n
  | .nextWeightAbsNonnegative, _, _ => True
  | .nextDefectNonnegative, n, j => j ≤ n + 1

instance (c : PremiseCode) (n j : ℕ) : Decidable (c.Guard n j) := by
  cases c <;> simp [Guard] <;> infer_instance

/-- Every native premise has the claimed actual meaning. -/
theorem sound
    (c : PremiseCode) (g : GeneratorExpr) (K : ℕ)
    (H : ℕ → ℕ → ℝ) (n j : ℕ)
    (hgood : FluxGood K (generatorFlux g) n) (hguard : c.Guard n j) :
    0 ≤ (c.expr g).eval K H n j := by
  cases c with
  | coefficientNonnegative =>
      change 0 ≤ (K : ℝ)
      exact Nat.cast_nonneg K
  | currentLocal =>
      exact (generatedCurrentLocalPremise_nonneg_iff g K H n j).2
        (hgood.1 j hguard)
  | currentBoundary =>
      exact (generatedCurrentBoundaryPremise_nonneg_iff g K H n j).2 hgood.2
  | currentWeightAbsNonnegative =>
      exact abs_nonneg _
  | currentDefectNonnegative =>
      exact cancellationDefect_nonneg actualNormalizedMoment n j hguard
  | nextWeightAbsNonnegative =>
      exact abs_nonneg _
  | nextDefectNonnegative =>
      exact cancellationDefect_nonneg actualNormalizedMoment (n + 1) j hguard

end PremiseCode

/-- A nonnegative rational multiple of one fixed native premise. -/
structure NativeWeightedPremise where
  multiplier : ℚ
  code : PremiseCode
  deriving DecidableEq, Repr

namespace NativeWeightedPremise

/-- Forget only the opcode wrapper after selecting its generated expression. -/
def toWeightedPremise (g : GeneratorExpr)
    (t : NativeWeightedPremise) : WeightedPremise where
  multiplier := t.multiplier
  premise := t.code.expr g

/-- Explicit guard for one encoded premise. -/
def Guard (t : NativeWeightedPremise) (n j : ℕ) : Prop := t.code.Guard n j

instance (t : NativeWeightedPremise) (n j : ℕ) : Decidable (t.Guard n j) := by
  unfold Guard
  infer_instance

/-- One guarded weighted-premise opcode denotes a nonnegative actual
expression whenever the current row satisfies the induction hypothesis. -/
theorem sound
    (t : NativeWeightedPremise) (g : GeneratorExpr) (K : ℕ)
    (H : ℕ → ℕ → ℝ) (n j : ℕ)
    (hgood : FluxGood K (generatorFlux g) n) (hguard : t.Guard n j) :
    0 ≤ (t.code.expr g).eval K H n j := by
  exact t.code.sound g K H n j hgood hguard

end NativeWeightedPremise

/-- A native arithmetic certificate carries only fixed premise opcodes and a
finite checked equality derivation. -/
structure NativeArithmeticCertificate where
  terms : List NativeWeightedPremise
  equality : EqProof
  deriving DecidableEq, Repr

namespace NativeArithmeticCertificate

/-- Erase opcode wrappers only after their fixed meanings have been selected. -/
def toArithmetic (C : NativeArithmeticCertificate)
    (g : GeneratorExpr) : ArithmeticCertificate where
  terms := C.terms.map (NativeWeightedPremise.toWeightedPremise g)
  equality := C.equality

/-- Generic arithmetic check against a kernel-generated target. -/
def checkAgainst (C : NativeArithmeticCertificate)
    (g : GeneratorExpr) (goal : FixedExpr) : Bool :=
  (C.toArithmetic g).checkAgainst goal

end NativeArithmeticCertificate

/-- Guarded native premises supply every semantic premise required by the
generic checked arithmetic layer. -/
theorem nativePremises_nonnegative
    (terms : List NativeWeightedPremise) (g : GeneratorExpr)
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ)
    (hgood : FluxGood K (generatorFlux g) n)
    (hguards : ∀ t ∈ terms, t.Guard n j) :
    ∀ t ∈ terms.map (NativeWeightedPremise.toWeightedPremise g),
      0 ≤ t.premise.eval K H n j := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact s.sound g K H n j hgood (hguards s hs)

/-- A checked native certificate is sound once all its explicit guards hold. -/
theorem NativeArithmeticCertificate.checkAgainst_sound
    (C : NativeArithmeticCertificate) (g : GeneratorExpr) (goal : FixedExpr)
    (hcheck : C.checkAgainst g goal = true)
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ)
    (hgood : FluxGood K (generatorFlux g) n)
    (hguards : ∀ t ∈ C.terms, t.Guard n j) :
    0 ≤ goal.eval K H n j := by
  exact (C.toArithmetic g).checkAgainst_sound goal hcheck K H n j
    (nativePremises_nonnegative C.terms g K H n j hgood hguards)

end W9Certificate.Forward
