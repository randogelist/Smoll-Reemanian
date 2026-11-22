import W9Certificate.Forward.StrictChecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict checker grammar: candidate universal rejection proof

This file is a STATIC, UNVERIFIED A-tier candidate prepared from the pinned
StrictChecker/NativePremises/CheckedArithmetic grammar.

It does not disprove RH. It argues that the existing seven-premise *syntactic*
certificate language cannot represent its kernel-generated local successor
goal, using an abstract ring valuation which is NOT actual xi/zeta data.

Do not use this file as A-tier evidence without authorized external compilation,
exact-type checking, and a fresh transitive axiom audit.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate.Forward

namespace FixedExpr

/-- Evaluation in an arbitrary real-algebra valuation of the fixed atoms. -/
def evalUnder (ρ : FixedAtom → ℝ) : FixedExpr → ℝ
  | .const q => (q : ℝ)
  | .atom a => ρ a
  | .add a b => a.evalUnder ρ + b.evalUnder ρ
  | .sub a b => a.evalUnder ρ - b.evalUnder ρ
  | .mul a b => a.evalUnder ρ * b.evalUnder ρ

end FixedExpr

namespace EqProof

/-- Checked algebraic identities hold under arbitrary valuations, not merely
under the actual xi evaluation. -/
theorem soundUnder (p : EqProof) (hcheck : p.check = true)
    (ρ : FixedAtom → ℝ) :
    p.lhs.evalUnder ρ = p.rhs.evalUnder ρ := by
  induction p with
  | refl e => rfl
  | symm p ih =>
      change p.rhs.evalUnder ρ = p.lhs.evalUnder ρ
      exact (ih hcheck).symm
  | trans p q ihp ihq =>
      have h : p.check = true ∧ q.check = true ∧ p.rhs = q.lhs := by
        simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      rcases h with ⟨hp, hq, hm⟩
      change p.lhs.evalUnder ρ = q.rhs.evalUnder ρ
      calc
        p.lhs.evalUnder ρ = p.rhs.evalUnder ρ := ihp hp
        _ = q.lhs.evalUnder ρ := by rw [hm]
        _ = q.rhs.evalUnder ρ := ihq hq
  | addCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.evalUnder ρ + q.lhs.evalUnder ρ =
        p.rhs.evalUnder ρ + q.rhs.evalUnder ρ
      rw [ihp hp, ihq hq]
  | subCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.evalUnder ρ - q.lhs.evalUnder ρ =
        p.rhs.evalUnder ρ - q.rhs.evalUnder ρ
      rw [ihp hp, ihq hq]
  | mulCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.evalUnder ρ * q.lhs.evalUnder ρ =
        p.rhs.evalUnder ρ * q.rhs.evalUnder ρ
      rw [ihp hp, ihq hq]
  | addComm a b =>
      change a.evalUnder ρ + b.evalUnder ρ = b.evalUnder ρ + a.evalUnder ρ
      exact add_comm _ _
  | addAssoc a b c =>
      change (a.evalUnder ρ + b.evalUnder ρ) + c.evalUnder ρ =
        a.evalUnder ρ + (b.evalUnder ρ + c.evalUnder ρ)
      exact add_assoc _ _ _
  | mulComm a b =>
      change a.evalUnder ρ * b.evalUnder ρ = b.evalUnder ρ * a.evalUnder ρ
      exact mul_comm _ _
  | mulAssoc a b c =>
      change (a.evalUnder ρ * b.evalUnder ρ) * c.evalUnder ρ =
        a.evalUnder ρ * (b.evalUnder ρ * c.evalUnder ρ)
      exact mul_assoc _ _ _
  | leftDistrib a b c =>
      change a.evalUnder ρ * (b.evalUnder ρ + c.evalUnder ρ) =
        a.evalUnder ρ * b.evalUnder ρ + a.evalUnder ρ * c.evalUnder ρ
      exact mul_add _ _ _
  | rightDistrib a b c =>
      change (a.evalUnder ρ + b.evalUnder ρ) * c.evalUnder ρ =
        a.evalUnder ρ * c.evalUnder ρ + b.evalUnder ρ * c.evalUnder ρ
      exact add_mul _ _ _
  | addZero a =>
      simpa [lhs, rhs, endpoints, FixedExpr.evalUnder] using
        (add_zero (a.evalUnder ρ))
  | zeroAdd a =>
      simpa [lhs, rhs, endpoints, FixedExpr.evalUnder] using
        (zero_add (a.evalUnder ρ))
  | mulOne a =>
      simpa [lhs, rhs, endpoints, FixedExpr.evalUnder] using
        (mul_one (a.evalUnder ρ))
  | oneMul a =>
      simpa [lhs, rhs, endpoints, FixedExpr.evalUnder] using
        (one_mul (a.evalUnder ρ))
  | mulZero a =>
      simpa [lhs, rhs, endpoints, FixedExpr.evalUnder] using
        (mul_zero (a.evalUnder ρ))
  | zeroMul a =>
      simpa [lhs, rhs, endpoints, FixedExpr.evalUnder] using
        (zero_mul (a.evalUnder ρ))
  | constEq q r =>
      have hqr : q = r := by
        simpa only [check, decide_eq_true_eq] using hcheck
      subst r
      rfl

end EqProof

/-- The finite weighted sum preserves nonnegativity in an arbitrary real
valuation, provided all checked multipliers and premises are nonnegative. -/
private theorem sumScaled_nonneg_under
    (terms : List WeightedPremise) (ρ : FixedAtom → ℝ)
    (hmult : ∀ t ∈ terms, 0 ≤ t.multiplier)
    (hprem : ∀ t ∈ terms, 0 ≤ t.premise.evalUnder ρ) :
    0 ≤ (sumScaled terms).evalUnder ρ := by
  induction terms with
  | nil => simp [sumScaled, FixedExpr.evalUnder]
  | cons t ts ih =>
      have hq : 0 ≤ (t.multiplier : ℝ) := by
        exact_mod_cast (hmult t (by simp))
      have ht : 0 ≤ (t.multiplier : ℝ) * t.premise.evalUnder ρ :=
        mul_nonneg hq (hprem t (by simp))
      have hrest : 0 ≤ (sumScaled ts).evalUnder ρ := by
        apply ih
        · intro s hs
          exact hmult s (by simp [hs])
        · intro s hs
          exact hprem s (by simp [hs])
      simpa [sumScaled, FixedExpr.evalUnder] using add_nonneg ht hrest

namespace ArithmeticCertificate

/-- Generalized checker soundness without any actual-moment interpretation. -/
theorem checkAgainst_soundUnder (C : ArithmeticCertificate) (goal : FixedExpr)
    (hcheck : C.checkAgainst goal = true) (ρ : FixedAtom → ℝ)
    (hprem : ∀ t ∈ C.terms, 0 ≤ t.premise.evalUnder ρ) :
    0 ≤ goal.evalUnder ρ := by
  have h : multipliersNonnegative C.terms = true ∧
      C.equality.check = true ∧ C.equality.lhs = goal ∧
      C.equality.rhs = sumScaled C.terms := by
    simpa only [checkAgainst, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  rcases h with ⟨hmult, heq, hlhs, hrhs⟩
  have hsum : 0 ≤ (sumScaled C.terms).evalUnder ρ :=
    sumScaled_nonneg_under C.terms ρ
      (multipliersNonnegative_sound C.terms hmult) hprem
  have hrhsNonneg : 0 ≤ C.equality.rhs.evalUnder ρ := by
    rw [hrhs]
    exact hsum
  have hlhsNonneg : 0 ≤ C.equality.lhs.evalUnder ρ := by
    rw [C.equality.soundUnder heq ρ]
    exact hrhsNonneg
  rw [hlhs] at hlhsNonneg
  exact hlhsNonneg

end ArithmeticCertificate

namespace NativeArithmeticCertificate

/-- A checked native certificate cannot distinguish the actual valuation
from any other real valuation making all of its fixed coded premises true. -/
theorem checkAgainst_soundUnder (C : NativeArithmeticCertificate)
    (g : GeneratorExpr) (goal : FixedExpr)
    (hcheck : C.checkAgainst g goal = true) (ρ : FixedAtom → ℝ)
    (hprem : ∀ t ∈ C.terms, 0 ≤ (t.code.expr g).evalUnder ρ) :
    0 ≤ goal.evalUnder ρ := by
  have hprem' : ∀ t ∈ (C.toArithmetic g).terms,
      0 ≤ t.premise.evalUnder ρ := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact hprem s hs
  exact (C.toArithmetic g).checkAgainst_soundUnder goal hcheck ρ hprem'

end NativeArithmeticCertificate

namespace GeneratorExpr

/-- Substitution of rational generator expressions is correct under any
abstract real valuation of the fixed atoms. -/
theorem toFixed_evalUnder (g : GeneratorExpr) (row col : FixedExpr)
    (ρ : FixedAtom → ℝ) :
    (g.toFixed row col).evalUnder ρ =
      g.evalReal (row.evalUnder ρ) (col.evalUnder ρ) := by
  induction g with
  | const q => rfl
  | row => rfl
  | col => rfl
  | add a b iha ihb =>
      simp only [toFixed, FixedExpr.evalUnder, evalReal, iha, ihb]
  | sub a b iha ihb =>
      simp only [toFixed, FixedExpr.evalUnder, evalReal, iha, ihb]
  | mul a b iha ihb =>
      simp only [toFixed, FixedExpr.evalUnder, evalReal, iha, ihb]

end GeneratorExpr

/-- The special valuation is deliberately NOT the actual ξ valuation. -/
private def defectDelta (g : GeneratorExpr) : ℝ :=
  g.evalReal 9 1 - g.evalReal 9 0

private def badValuation (g : GeneratorExpr) : FixedAtom → ℝ
  | .rowCast => 8
  | .nextDefect => |defectDelta g| + 1
  | _ => 0

private theorem bad_currentFlux (g : GeneratorExpr) :
    (currentFluxExpr g).evalUnder (badValuation g) = 0 := by
  simp [currentFluxExpr, anchoredGeneratorAt, indexRow, indexCol,
    FixedExpr.evalUnder, badValuation]

private theorem bad_currentFluxSucc (g : GeneratorExpr) :
    (currentFluxSuccExpr g).evalUnder (badValuation g) = 0 := by
  simp [currentFluxSuccExpr, anchoredGeneratorAt, indexRow, indexCol,
    FixedExpr.evalUnder, badValuation]

private theorem bad_currentBoundaryLeft (g : GeneratorExpr) :
    (currentBoundaryLeftExpr g).evalUnder (badValuation g) = 0 := by
  simp [currentBoundaryLeftExpr, anchoredGeneratorAt, indexRow,
    FixedExpr.evalUnder, badValuation]

private theorem bad_currentBoundaryRight (g : GeneratorExpr) :
    (currentBoundaryRightExpr g).evalUnder (badValuation g) = 0 := by
  simp [currentBoundaryRightExpr, anchoredGeneratorAt, indexRow,
    FixedExpr.evalUnder, badValuation]

private theorem bad_nextFlux (g : GeneratorExpr) :
    (nextFluxExpr g).evalUnder (badValuation g) = g.evalReal 9 0 := by
  simp [nextFluxExpr, anchoredGeneratorAt, GeneratorExpr.toFixed_evalUnder,
    indexRow, indexCol, FixedExpr.evalUnder, badValuation]
  norm_num

private theorem bad_nextFluxSucc (g : GeneratorExpr) :
    (nextFluxSuccExpr g).evalUnder (badValuation g) = g.evalReal 9 1 := by
  simp [nextFluxSuccExpr, anchoredGeneratorAt, GeneratorExpr.toFixed_evalUnder,
    indexRow, indexCol, FixedExpr.evalUnder, badValuation]
  norm_num

/-- Every listed native premise is nonnegative under the abstract valuation. -/
private theorem bad_premises_nonneg (g : GeneratorExpr) (c : PremiseCode) :
    0 ≤ (c.expr g).evalUnder (badValuation g) := by
  cases c with
  | coefficientNonnegative =>
      change (0 : ℝ) ≤ 0
      norm_num
  | currentLocal =>
      change (0 : ℝ) ≤ 0 * 0 +
        ((currentFluxSuccExpr g).evalUnder (badValuation g) -
          (currentFluxExpr g).evalUnder (badValuation g)) - 0
      rw [bad_currentFlux, bad_currentFluxSucc]
      norm_num
  | currentBoundary =>
      change (0 : ℝ) ≤ (currentBoundaryLeftExpr g).evalUnder (badValuation g) -
        (currentBoundaryRightExpr g).evalUnder (badValuation g)
      rw [bad_currentBoundaryLeft, bad_currentBoundaryRight]
      norm_num
  | currentWeightAbsNonnegative =>
      change (0 : ℝ) ≤ 0
      norm_num
  | currentDefectNonnegative =>
      change (0 : ℝ) ≤ 0
      norm_num
  | nextWeightAbsNonnegative =>
      change (0 : ℝ) ≤ 0
      norm_num
  | nextDefectNonnegative =>
      change (0 : ℝ) ≤ |defectDelta g| + 1
      positivity

/-- The required local next-row goal is strictly negative under the same
valuation that satisfies every available premise. -/
private theorem bad_localGoal_neg (g : GeneratorExpr) :
    (generatedLocalGoal g).evalUnder (badValuation g) < 0 := by
  have hcalc :
      (generatedLocalGoal g).evalUnder (badValuation g) =
        defectDelta g - (|defectDelta g| + 1) := by
    change (0 : ℝ) * 0 +
      ((nextFluxSuccExpr g).evalUnder (badValuation g) -
        (nextFluxExpr g).evalUnder (badValuation g)) -
      (|defectDelta g| + 1) = _
    rw [bad_nextFlux, bad_nextFluxSucc]
    simp only [zero_mul, zero_add, defectDelta]
  rw [hcalc]
  have h : defectDelta g ≤ |defectDelta g| := le_abs_self _
  linarith

/-- The unchanged checker grammar cannot accept even its left-region goal. -/
theorem no_left_certificate (g : GeneratorExpr) (C : NativeArithmeticCertificate) :
    C.checkAgainst g (generatedLocalGoal g) = false := by
  cases hcheck : C.checkAgainst g (generatedLocalGoal g) with
  | false => rfl
  | true =>
      have hnonneg := C.checkAgainst_soundUnder g (generatedLocalGoal g)
        hcheck (badValuation g) (by
          intro t _ht
          exact bad_premises_nonneg g t.code)
      have hnegative := bad_localGoal_neg g
      exact False.elim ((not_le_of_gt hnegative) hnonneg)

/-- No regional certificate is valid for the unchanged seven-premise grammar. -/
theorem RegionalCertificates.not_valid (C : RegionalCertificates)
    (g : GeneratorExpr) : ¬ C.Valid g := by
  intro h
  have hleft := h.1
  rw [no_left_certificate g C.left] at hleft
  cases hleft

/-- The original raw strict checker rejects every packet, whatever finite
polynomial generator or rational equality tree it contains. -/
theorem ForwardWitness.check_false (W : ForwardWitness) : W.check = false := by
  cases hcheck : W.check with
  | false => rfl
  | true =>
      have hvalid : W.certificates.Valid W.generator :=
        (ForwardWitness.check_eq_true_iff W).mp hcheck
      exact False.elim (RegionalCertificates.not_valid W.certificates W.generator hvalid)

/-- Equivalent impossibility formulation for the unchanged checker. -/
theorem no_accepted_forwardWitness :
    ¬ ∃ W : ForwardWitness, W.check = true := by
  rintro ⟨W, hW⟩
  rw [ForwardWitness.check_false W] at hW
  cases hW

end W9Certificate.Forward