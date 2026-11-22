import W9Certificate.Forward.StrictChecker
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith

/-!
# The current strict checker has an empty acceptance space

The generated local goal contains the atom `nextDefect` with coefficient `-1`.
Every native premise exposed by the current registry contains that atom with
coefficient either `0` or `1`, and the arithmetic checker permits only
nonnegative rational multipliers. Mapping fixed expressions to `ℚ[X]`, with
`nextDefect` sent to `X` and every other atom sent to zero, makes this sign
obstruction kernel-visible.

This module diagnoses the current checker grammar. It does not rule out an
amended checker with a separately proved signed current-to-next bridge.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate.Forward

namespace FixedExpr

/-- Polynomial probe recording only occurrences of the next-row defect atom. -/
def nextDefectPolynomial : FixedExpr → Polynomial ℚ
  | .const q => Polynomial.C q
  | .atom .nextDefect => Polynomial.X
  | .atom _ => 0
  | .add a b => a.nextDefectPolynomial + b.nextDefectPolynomial
  | .sub a b => a.nextDefectPolynomial - b.nextDefectPolynomial
  | .mul a b => a.nextDefectPolynomial * b.nextDefectPolynomial

/-- An expression whose defect probe is constant. -/
def ProbeConstant (e : FixedExpr) : Prop :=
  ∃ q : ℚ, e.nextDefectPolynomial = Polynomial.C q

namespace ProbeConstant

protected theorem const (q : ℚ) : ProbeConstant (.const q) := ⟨q, rfl⟩

protected theorem atom_of_ne {a : FixedAtom} (h : a ≠ .nextDefect) :
    ProbeConstant (.atom a) := by
  refine ⟨0, ?_⟩
  cases a <;> simp_all [nextDefectPolynomial]

protected theorem add {a b : FixedExpr}
    (ha : ProbeConstant a) (hb : ProbeConstant b) :
    ProbeConstant (.add a b) := by
  rcases ha with ⟨qa, ha⟩
  rcases hb with ⟨qb, hb⟩
  refine ⟨qa + qb, ?_⟩
  change a.nextDefectPolynomial + b.nextDefectPolynomial = Polynomial.C (qa + qb)
  rw [ha, hb]
  exact Polynomial.C_add.symm

protected theorem sub {a b : FixedExpr}
    (ha : ProbeConstant a) (hb : ProbeConstant b) :
    ProbeConstant (.sub a b) := by
  rcases ha with ⟨qa, ha⟩
  rcases hb with ⟨qb, hb⟩
  refine ⟨qa - qb, ?_⟩
  change a.nextDefectPolynomial - b.nextDefectPolynomial = Polynomial.C (qa - qb)
  rw [ha, hb]
  exact Polynomial.C_sub.symm

protected theorem mul {a b : FixedExpr}
    (ha : ProbeConstant a) (hb : ProbeConstant b) :
    ProbeConstant (.mul a b) := by
  rcases ha with ⟨qa, ha⟩
  rcases hb with ⟨qb, hb⟩
  refine ⟨qa * qb, ?_⟩
  change a.nextDefectPolynomial * b.nextDefectPolynomial = Polynomial.C (qa * qb)
  rw [ha, hb]
  exact Polynomial.C_mul.symm

protected theorem coeff_one_eq_zero {e : FixedExpr} (h : ProbeConstant e) :
    e.nextDefectPolynomial.coeff 1 = 0 := by
  rcases h with ⟨q, hq⟩
  rw [hq]
  simp

end ProbeConstant
end FixedExpr

namespace GeneratorExpr

/-- Substituting probe-constant row and column expressions remains probe-constant. -/
theorem toFixed_probeConstant (g : GeneratorExpr) {row col : FixedExpr}
    (hrow : row.ProbeConstant) (hcol : col.ProbeConstant) :
    (g.toFixed row col).ProbeConstant := by
  induction g with
  | const q => exact FixedExpr.ProbeConstant.const q
  | row => exact hrow
  | col => exact hcol
  | add a b iha ihb =>
      exact FixedExpr.ProbeConstant.add iha ihb
  | sub a b iha ihb =>
      exact FixedExpr.ProbeConstant.sub iha ihb
  | mul a b iha ihb =>
      exact FixedExpr.ProbeConstant.mul iha ihb

end GeneratorExpr

private theorem indexRow_probeConstant : indexRow.ProbeConstant := by
  unfold indexRow
  exact FixedExpr.ProbeConstant.atom_of_ne (by decide)

private theorem indexCol_probeConstant : indexCol.ProbeConstant := by
  unfold indexCol
  exact FixedExpr.ProbeConstant.atom_of_ne (by decide)

private theorem anchoredGeneratorAt_probeConstant
    (g : GeneratorExpr) {row col : FixedExpr}
    (hrow : row.ProbeConstant) (hcol : col.ProbeConstant) :
    (anchoredGeneratorAt g row col).ProbeConstant := by
  unfold anchoredGeneratorAt
  exact FixedExpr.ProbeConstant.mul
    (FixedExpr.ProbeConstant.sub hrow (FixedExpr.ProbeConstant.const 8))
    (g.toFixed_probeConstant hrow hcol)

private theorem currentFluxExpr_probeConstant (g : GeneratorExpr) :
    (currentFluxExpr g).ProbeConstant := by
  unfold currentFluxExpr
  exact anchoredGeneratorAt_probeConstant g indexRow_probeConstant indexCol_probeConstant

private theorem currentFluxSuccExpr_probeConstant (g : GeneratorExpr) :
    (currentFluxSuccExpr g).ProbeConstant := by
  unfold currentFluxSuccExpr
  exact anchoredGeneratorAt_probeConstant g indexRow_probeConstant
    (FixedExpr.ProbeConstant.add indexCol_probeConstant
      (FixedExpr.ProbeConstant.const 1))

private theorem nextFluxExpr_probeConstant (g : GeneratorExpr) :
    (nextFluxExpr g).ProbeConstant := by
  unfold nextFluxExpr
  exact anchoredGeneratorAt_probeConstant g
    (FixedExpr.ProbeConstant.add indexRow_probeConstant
      (FixedExpr.ProbeConstant.const 1))
    indexCol_probeConstant

private theorem nextFluxSuccExpr_probeConstant (g : GeneratorExpr) :
    (nextFluxSuccExpr g).ProbeConstant := by
  unfold nextFluxSuccExpr
  exact anchoredGeneratorAt_probeConstant g
    (FixedExpr.ProbeConstant.add indexRow_probeConstant
      (FixedExpr.ProbeConstant.const 1))
    (FixedExpr.ProbeConstant.add indexCol_probeConstant
      (FixedExpr.ProbeConstant.const 1))

private theorem currentBoundaryLeftExpr_probeConstant (g : GeneratorExpr) :
    (currentBoundaryLeftExpr g).ProbeConstant := by
  unfold currentBoundaryLeftExpr
  exact anchoredGeneratorAt_probeConstant g indexRow_probeConstant
    (FixedExpr.ProbeConstant.const 0)

private theorem currentBoundaryRightExpr_probeConstant (g : GeneratorExpr) :
    (currentBoundaryRightExpr g).ProbeConstant := by
  unfold currentBoundaryRightExpr
  exact anchoredGeneratorAt_probeConstant g indexRow_probeConstant
    (FixedExpr.ProbeConstant.add indexRow_probeConstant
      (FixedExpr.ProbeConstant.const 1))

private theorem nextBoundaryLeftExpr_probeConstant (g : GeneratorExpr) :
    (nextBoundaryLeftExpr g).ProbeConstant := by
  unfold nextBoundaryLeftExpr
  exact anchoredGeneratorAt_probeConstant g
    (FixedExpr.ProbeConstant.add indexRow_probeConstant
      (FixedExpr.ProbeConstant.const 1))
    (FixedExpr.ProbeConstant.const 0)

private theorem nextBoundaryRightExpr_probeConstant (g : GeneratorExpr) :
    (nextBoundaryRightExpr g).ProbeConstant := by
  unfold nextBoundaryRightExpr
  exact anchoredGeneratorAt_probeConstant g
    (FixedExpr.ProbeConstant.add indexRow_probeConstant
      (FixedExpr.ProbeConstant.const 1))
    (FixedExpr.ProbeConstant.add indexRow_probeConstant
      (FixedExpr.ProbeConstant.const 2))

private theorem generatedCurrentLocalPremise_probeConstant (g : GeneratorExpr) :
    (generatedCurrentLocalPremise g).ProbeConstant := by
  unfold generatedCurrentLocalPremise
  exact FixedExpr.ProbeConstant.sub
    (FixedExpr.ProbeConstant.add
      (FixedExpr.ProbeConstant.mul
        (FixedExpr.ProbeConstant.atom_of_ne (by decide))
        (FixedExpr.ProbeConstant.atom_of_ne (by decide)))
      (FixedExpr.ProbeConstant.sub
        (currentFluxSuccExpr_probeConstant g)
        (currentFluxExpr_probeConstant g)))
    (FixedExpr.ProbeConstant.atom_of_ne (by decide))

private theorem generatedCurrentBoundaryPremise_probeConstant (g : GeneratorExpr) :
    (generatedCurrentBoundaryPremise g).ProbeConstant := by
  unfold generatedCurrentBoundaryPremise
  exact FixedExpr.ProbeConstant.sub
    (currentBoundaryLeftExpr_probeConstant g)
    (currentBoundaryRightExpr_probeConstant g)

/-- Every current native premise except `nextDefectNonnegative` has zero
coefficient at the next-defect probe. -/
theorem PremiseCode.expr_probeConstant_of_ne
    (c : PremiseCode) (hc : c ≠ .nextDefectNonnegative)
    (g : GeneratorExpr) : (c.expr g).ProbeConstant := by
  cases c with
  | coefficientNonnegative =>
      exact FixedExpr.ProbeConstant.atom_of_ne (by decide)
  | currentLocal => exact generatedCurrentLocalPremise_probeConstant g
  | currentBoundary => exact generatedCurrentBoundaryPremise_probeConstant g
  | currentWeightAbsNonnegative =>
      exact FixedExpr.ProbeConstant.atom_of_ne (by decide)
  | currentDefectNonnegative =>
      exact FixedExpr.ProbeConstant.atom_of_ne (by decide)
  | nextWeightAbsNonnegative =>
      exact FixedExpr.ProbeConstant.atom_of_ne (by decide)
  | nextDefectNonnegative => exact (hc rfl).elim

/-- Every native premise has a nonnegative coefficient of `nextDefect`. -/
theorem PremiseCode.nextDefectCoefficient_nonnegative
    (c : PremiseCode) (g : GeneratorExpr) :
    0 ≤ (c.expr g).nextDefectPolynomial.coeff 1 := by
  by_cases hc : c = .nextDefectNonnegative
  · subst c
    simp [PremiseCode.expr, FixedExpr.nextDefectPolynomial]
  · have hconst := c.expr_probeConstant_of_ne hc g
    rw [FixedExpr.ProbeConstant.coeff_one_eq_zero hconst]

/-- The kernel-generated local goal has coefficient exactly `-1` at the
next-defect probe, independently of the chosen finite generator. -/
theorem generatedLocalGoal_nextDefectCoefficient (g : GeneratorExpr) :
    (generatedLocalGoal g).nextDefectPolynomial.coeff 1 = (-1 : ℚ) := by
  let prefix : FixedExpr :=
    .add
      (.mul (.atom .coefficient) (.atom .nextWeightAbs))
      (.sub (nextFluxSuccExpr g) (nextFluxExpr g))
  have hprefix : prefix.ProbeConstant := by
    exact FixedExpr.ProbeConstant.add
      (FixedExpr.ProbeConstant.mul
        (FixedExpr.ProbeConstant.atom_of_ne (by decide))
        (FixedExpr.ProbeConstant.atom_of_ne (by decide)))
      (FixedExpr.ProbeConstant.sub
        (nextFluxSuccExpr_probeConstant g)
        (nextFluxExpr_probeConstant g))
  have hzero : prefix.nextDefectPolynomial.coeff 1 = 0 :=
    FixedExpr.ProbeConstant.coeff_one_eq_zero hprefix
  change (prefix.sub (.atom .nextDefect)).nextDefectPolynomial.coeff 1 = (-1 : ℚ)
  simp only [FixedExpr.nextDefectPolynomial, Polynomial.coeff_sub,
    hzero, Polynomial.coeff_X_one]
  norm_num

namespace EqProof

/-- Checked ring identities remain valid under the polynomial probe. -/
theorem nextDefectPolynomial_sound
    (p : EqProof) (hcheck : p.check = true) :
    p.lhs.nextDefectPolynomial = p.rhs.nextDefectPolynomial := by
  induction p with
  | refl e => rfl
  | symm p ih => exact (ih hcheck).symm
  | trans p q ihp ihq =>
      have h : p.check = true ∧ q.check = true ∧ p.rhs = q.lhs := by
        simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      rcases h with ⟨hp, hq, hm⟩
      calc
        p.lhs.nextDefectPolynomial = p.rhs.nextDefectPolynomial := ihp hp
        _ = q.lhs.nextDefectPolynomial := by rw [hm]
        _ = q.rhs.nextDefectPolynomial := ihq hq
  | addCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.nextDefectPolynomial + q.lhs.nextDefectPolynomial =
        p.rhs.nextDefectPolynomial + q.rhs.nextDefectPolynomial
      rw [ihp hp, ihq hq]
  | subCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.nextDefectPolynomial - q.lhs.nextDefectPolynomial =
        p.rhs.nextDefectPolynomial - q.rhs.nextDefectPolynomial
      rw [ihp hp, ihq hq]
  | mulCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.nextDefectPolynomial * q.lhs.nextDefectPolynomial =
        p.rhs.nextDefectPolynomial * q.rhs.nextDefectPolynomial
      rw [ihp hp, ihq hq]
  | addComm a b =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (add_comm a.nextDefectPolynomial b.nextDefectPolynomial)
  | addAssoc a b c =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (add_assoc a.nextDefectPolynomial b.nextDefectPolynomial c.nextDefectPolynomial)
  | mulComm a b =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (mul_comm a.nextDefectPolynomial b.nextDefectPolynomial)
  | mulAssoc a b c =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (mul_assoc a.nextDefectPolynomial b.nextDefectPolynomial c.nextDefectPolynomial)
  | leftDistrib a b c =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (mul_add a.nextDefectPolynomial b.nextDefectPolynomial c.nextDefectPolynomial)
  | rightDistrib a b c =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (add_mul a.nextDefectPolynomial b.nextDefectPolynomial c.nextDefectPolynomial)
  | addZero a =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (add_zero a.nextDefectPolynomial)
  | zeroAdd a =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (zero_add a.nextDefectPolynomial)
  | mulOne a =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (mul_one a.nextDefectPolynomial)
  | oneMul a =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (one_mul a.nextDefectPolynomial)
  | mulZero a =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (mul_zero a.nextDefectPolynomial)
  | zeroMul a =>
      simpa [lhs, rhs, endpoints, FixedExpr.nextDefectPolynomial] using
        (zero_mul a.nextDefectPolynomial)
  | constEq q r =>
      have hqr : q = r := by
        simpa only [check, decide_eq_true_eq] using hcheck
      subst r
      rfl

end EqProof

/-- A nonnegative weighted sum of premises with nonnegative probe coefficients
has a nonnegative next-defect coefficient. -/
theorem sumScaled_nextDefectCoefficient_nonnegative
    (terms : List WeightedPremise)
    (hmult : ∀ t ∈ terms, 0 ≤ t.multiplier)
    (hprem : ∀ t ∈ terms,
      0 ≤ t.premise.nextDefectPolynomial.coeff 1) :
    0 ≤ (sumScaled terms).nextDefectPolynomial.coeff 1 := by
  induction terms with
  | nil => simp [sumScaled, FixedExpr.nextDefectPolynomial]
  | cons t ts ih =>
      have ht : 0 ≤ t.multiplier * t.premise.nextDefectPolynomial.coeff 1 :=
        mul_nonneg (hmult t (by simp)) (hprem t (by simp))
      have hrest : 0 ≤ (sumScaled ts).nextDefectPolynomial.coeff 1 := by
        apply ih
        · intro s hs
          exact hmult s (by simp [hs])
        · intro s hs
          exact hprem s (by simp [hs])
      simpa [sumScaled, FixedExpr.nextDefectPolynomial,
        Polynomial.coeff_C_mul] using add_nonneg ht hrest

private theorem mappedNativePremises_nextDefectCoefficient_nonnegative
    (terms : List NativeWeightedPremise) (g : GeneratorExpr) :
    ∀ t ∈ terms.map (NativeWeightedPremise.toWeightedPremise g),
      0 ≤ t.premise.nextDefectPolynomial.coeff 1 := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  exact s.code.nextDefectCoefficient_nonnegative g

/-- No native arithmetic certificate in the current registry can check the
kernel-generated local goal. -/
theorem NativeArithmeticCertificate.generatedLocalGoal_not_checked
    (C : NativeArithmeticCertificate) (g : GeneratorExpr) :
    C.checkAgainst g (generatedLocalGoal g) ≠ true := by
  intro hcheck
  have h : multipliersNonnegative (C.toArithmetic g).terms = true ∧
      (C.toArithmetic g).equality.check = true ∧
      (C.toArithmetic g).equality.lhs = generatedLocalGoal g ∧
      (C.toArithmetic g).equality.rhs = sumScaled (C.toArithmetic g).terms := by
    simpa only [NativeArithmeticCertificate.checkAgainst,
      ArithmeticCertificate.checkAgainst, Bool.and_eq_true,
      decide_eq_true_eq] using hcheck
  rcases h with ⟨hmultCheck, heqCheck, hlhs, hrhs⟩
  have hpoly := (C.toArithmetic g).equality.nextDefectPolynomial_sound heqCheck
  rw [hlhs, hrhs] at hpoly
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 1) hpoly
  have hmult := multipliersNonnegative_sound
    (C.toArithmetic g).terms hmultCheck
  have hprem : ∀ t ∈ (C.toArithmetic g).terms,
      0 ≤ t.premise.nextDefectPolynomial.coeff 1 := by
    simpa only [NativeArithmeticCertificate.toArithmetic] using
      mappedNativePremises_nextDefectCoefficient_nonnegative C.terms g
  have hsum := sumScaled_nextDefectCoefficient_nonnegative
    (C.toArithmetic g).terms hmult hprem
  rw [generatedLocalGoal_nextDefectCoefficient g] at hcoeff
  linarith

/-- Boolean form of the local obstruction. -/
theorem NativeArithmeticCertificate.generatedLocalGoal_check_eq_false
    (C : NativeArithmeticCertificate) (g : GeneratorExpr) :
    C.checkAgainst g (generatedLocalGoal g) = false := by
  cases h : C.checkAgainst g (generatedLocalGoal g) with
  | false => rfl
  | true => exact False.elim (C.generatedLocalGoal_not_checked g h)

/-- The regional checker is empty under the current native-premise registry. -/
theorem RegionalCertificates.current_check_eq_false
    (C : RegionalCertificates) (g : GeneratorExpr) :
    C.check g = false := by
  cases h : C.check g with
  | false => rfl
  | true =>
      have hvalid : C.Valid g := (check_eq_true_iff C g).mp h
      exact False.elim (C.left.generatedLocalGoal_not_checked g hvalid.1)

/-- Every current raw forward witness is rejected. -/
theorem ForwardWitness.current_check_eq_false (W : ForwardWitness) :
    W.check = false := by
  change W.certificates.check W.generator = false
  exact W.certificates.current_check_eq_false W.generator

/-- There is no accepted witness in the present checker grammar. -/
theorem no_current_checkedForwardWitness :
    ¬ ∃ W : ForwardWitness, W.check = true := by
  rintro ⟨W, hW⟩
  rw [W.current_check_eq_false] at hW
  contradiction

end W9Certificate.Forward
