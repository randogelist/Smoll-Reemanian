import W9Certificate.Forward.FixedGoals

/-!
# Checked arithmetic composition over fixed actual goals

Finite derivations certify expression equalities using a small algebraic rule
set. A weighted certificate can then prove nonnegativity of a kernel-generated
goal from nonnegative premises and nonnegative rational multipliers.

This module is generic arithmetic. It does not supply the native premises or
prove any actual successor goal nonnegative.
-/

set_option autoImplicit false
noncomputable section

namespace W9Certificate.Forward

/-- A finite proof tree for equalities of fixed expressions. -/
inductive EqProof where
  | refl (e : FixedExpr)
  | symm (p : EqProof)
  | trans (p q : EqProof)
  | addCongr (p q : EqProof)
  | subCongr (p q : EqProof)
  | mulCongr (p q : EqProof)
  | addComm (a b : FixedExpr)
  | addAssoc (a b c : FixedExpr)
  | mulComm (a b : FixedExpr)
  | mulAssoc (a b c : FixedExpr)
  | leftDistrib (a b c : FixedExpr)
  | rightDistrib (a b c : FixedExpr)
  | addZero (a : FixedExpr)
  | zeroAdd (a : FixedExpr)
  | mulOne (a : FixedExpr)
  | oneMul (a : FixedExpr)
  | mulZero (a : FixedExpr)
  | zeroMul (a : FixedExpr)
  | constEq (q r : ℚ)
  deriving DecidableEq, Repr

namespace EqProof

/-- The two endpoints certified by a proof tree. -/
def endpoints : EqProof → FixedExpr × FixedExpr
  | .refl e => (e, e)
  | .symm p => (p.endpoints.2, p.endpoints.1)
  | .trans p q => (p.endpoints.1, q.endpoints.2)
  | .addCongr p q =>
      (.add p.endpoints.1 q.endpoints.1, .add p.endpoints.2 q.endpoints.2)
  | .subCongr p q =>
      (.sub p.endpoints.1 q.endpoints.1, .sub p.endpoints.2 q.endpoints.2)
  | .mulCongr p q =>
      (.mul p.endpoints.1 q.endpoints.1, .mul p.endpoints.2 q.endpoints.2)
  | .addComm a b => (.add a b, .add b a)
  | .addAssoc a b c => (.add (.add a b) c, .add a (.add b c))
  | .mulComm a b => (.mul a b, .mul b a)
  | .mulAssoc a b c => (.mul (.mul a b) c, .mul a (.mul b c))
  | .leftDistrib a b c => (.mul a (.add b c), .add (.mul a b) (.mul a c))
  | .rightDistrib a b c => (.mul (.add a b) c, .add (.mul a c) (.mul b c))
  | .addZero a => (.add a (.const 0), a)
  | .zeroAdd a => (.add (.const 0) a, a)
  | .mulOne a => (.mul a (.const 1), a)
  | .oneMul a => (.mul (.const 1) a, a)
  | .mulZero a => (.mul a (.const 0), .const 0)
  | .zeroMul a => (.mul (.const 0) a, .const 0)
  | .constEq q r => (.const q, .const r)

/-- Left endpoint of a checked equality. -/
def lhs (p : EqProof) : FixedExpr := p.endpoints.1

/-- Right endpoint of a checked equality. -/
def rhs (p : EqProof) : FixedExpr := p.endpoints.2

/-- Terminating structural checker for the equality proof tree. -/
def check : EqProof → Bool
  | .refl _ => true
  | .symm p => p.check
  | .trans p q => p.check && (q.check && decide (p.rhs = q.lhs))
  | .addCongr p q => p.check && q.check
  | .subCongr p q => p.check && q.check
  | .mulCongr p q => p.check && q.check
  | .addComm _ _ => true
  | .addAssoc _ _ _ => true
  | .mulComm _ _ => true
  | .mulAssoc _ _ _ => true
  | .leftDistrib _ _ _ => true
  | .rightDistrib _ _ _ => true
  | .addZero _ => true
  | .zeroAdd _ => true
  | .mulOne _ => true
  | .oneMul _ => true
  | .mulZero _ => true
  | .zeroMul _ => true
  | .constEq q r => decide (q = r)

/-- Every accepted equality proof denotes a true real equality under every
actual valuation of the fixed atoms. -/
theorem sound (p : EqProof) (hcheck : p.check = true)
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ) :
    p.lhs.eval K H n j = p.rhs.eval K H n j := by
  induction p with
  | refl e => rfl
  | symm p ih =>
      change p.rhs.eval K H n j = p.lhs.eval K H n j
      exact (ih hcheck).symm
  | trans p q ihp ihq =>
      have h : p.check = true ∧ q.check = true ∧ p.rhs = q.lhs := by
        simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      rcases h with ⟨hp, hq, hm⟩
      change p.lhs.eval K H n j = q.rhs.eval K H n j
      calc
        p.lhs.eval K H n j = p.rhs.eval K H n j := ihp hp
        _ = q.lhs.eval K H n j := by rw [hm]
        _ = q.rhs.eval K H n j := ihq hq
  | addCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.eval K H n j + q.lhs.eval K H n j =
        p.rhs.eval K H n j + q.rhs.eval K H n j
      rw [ihp hp, ihq hq]
  | subCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.eval K H n j - q.lhs.eval K H n j =
        p.rhs.eval K H n j - q.rhs.eval K H n j
      rw [ihp hp, ihq hq]
  | mulCongr p q ihp ihq =>
      have h : p.check = true ∧ q.check = true := by
        simpa only [check, Bool.and_eq_true] using hcheck
      rcases h with ⟨hp, hq⟩
      change p.lhs.eval K H n j * q.lhs.eval K H n j =
        p.rhs.eval K H n j * q.rhs.eval K H n j
      rw [ihp hp, ihq hq]
  | addComm a b =>
      change a.eval K H n j + b.eval K H n j = b.eval K H n j + a.eval K H n j
      exact add_comm _ _
  | addAssoc a b c =>
      change (a.eval K H n j + b.eval K H n j) + c.eval K H n j =
        a.eval K H n j + (b.eval K H n j + c.eval K H n j)
      exact add_assoc _ _ _
  | mulComm a b =>
      change a.eval K H n j * b.eval K H n j = b.eval K H n j * a.eval K H n j
      exact mul_comm _ _
  | mulAssoc a b c =>
      change (a.eval K H n j * b.eval K H n j) * c.eval K H n j =
        a.eval K H n j * (b.eval K H n j * c.eval K H n j)
      exact mul_assoc _ _ _
  | leftDistrib a b c =>
      change a.eval K H n j * (b.eval K H n j + c.eval K H n j) =
        a.eval K H n j * b.eval K H n j + a.eval K H n j * c.eval K H n j
      exact mul_add _ _ _
  | rightDistrib a b c =>
      change (a.eval K H n j + b.eval K H n j) * c.eval K H n j =
        a.eval K H n j * c.eval K H n j + b.eval K H n j * c.eval K H n j
      exact add_mul _ _ _
  | addZero a =>
      simpa [lhs, rhs, endpoints, FixedExpr.eval] using
        (add_zero (a.eval K H n j))
  | zeroAdd a =>
      simpa [lhs, rhs, endpoints, FixedExpr.eval] using
        (zero_add (a.eval K H n j))
  | mulOne a =>
      simpa [lhs, rhs, endpoints, FixedExpr.eval] using
        (mul_one (a.eval K H n j))
  | oneMul a =>
      simpa [lhs, rhs, endpoints, FixedExpr.eval] using
        (one_mul (a.eval K H n j))
  | mulZero a =>
      simpa [lhs, rhs, endpoints, FixedExpr.eval] using
        (mul_zero (a.eval K H n j))
  | zeroMul a =>
      simpa [lhs, rhs, endpoints, FixedExpr.eval] using
        (zero_mul (a.eval K H n j))
  | constEq q r =>
      have hqr : q = r := by
        simpa only [check, decide_eq_true_eq] using hcheck
      subst r
      rfl

end EqProof

/-- One nonnegative rational multiple of a premise expression. -/
structure WeightedPremise where
  multiplier : ℚ
  premise : FixedExpr
  deriving DecidableEq, Repr

/-- Exact finite weighted sum represented in the same expression language. -/
def sumScaled : List WeightedPremise → FixedExpr
  | [] => .const 0
  | t :: ts =>
      .add (.mul (.const t.multiplier) t.premise) (sumScaled ts)

/-- Finite check that every stored multiplier is nonnegative. -/
def multipliersNonnegative : List WeightedPremise → Bool
  | [] => true
  | t :: ts => decide (0 ≤ t.multiplier) && multipliersNonnegative ts

/-- The Boolean multiplier check has its literal finite semantic meaning. -/
theorem multipliersNonnegative_sound
    (terms : List WeightedPremise)
    (hcheck : multipliersNonnegative terms = true) :
    ∀ t ∈ terms, 0 ≤ t.multiplier := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
      have h : 0 ≤ t.multiplier ∧ multipliersNonnegative ts = true := by
        simpa only [multipliersNonnegative, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h.1
      · exact ih h.2 s hs

/-- Nonnegative premises and multipliers give a nonnegative weighted sum. -/
theorem sumScaled_eval_nonneg
    (terms : List WeightedPremise)
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ)
    (hmult : ∀ t ∈ terms, 0 ≤ t.multiplier)
    (hprem : ∀ t ∈ terms, 0 ≤ t.premise.eval K H n j) :
    0 ≤ (sumScaled terms).eval K H n j := by
  induction terms with
  | nil => simp [sumScaled, FixedExpr.eval]
  | cons t ts ih =>
      have hq : 0 ≤ (t.multiplier : ℝ) := by
        exact_mod_cast (hmult t (by simp))
      have ht : 0 ≤ (t.multiplier : ℝ) * t.premise.eval K H n j :=
        mul_nonneg hq (hprem t (by simp))
      have hrest : 0 ≤ (sumScaled ts).eval K H n j := by
        apply ih
        · intro s hs
          exact hmult s (by simp [hs])
        · intro s hs
          exact hprem s (by simp [hs])
      simpa [sumScaled, FixedExpr.eval] using add_nonneg ht hrest

/-- Finite equality and weighted-premise data. The target is supplied by the
kernel to `checkAgainst`, not stored in this structure. -/
structure ArithmeticCertificate where
  terms : List WeightedPremise
  equality : EqProof
  deriving DecidableEq, Repr

namespace ArithmeticCertificate

/-- Terminating checker against one kernel-generated target expression. -/
def checkAgainst (C : ArithmeticCertificate) (goal : FixedExpr) : Bool :=
  multipliersNonnegative C.terms &&
    (C.equality.check &&
      (decide (C.equality.lhs = goal) &&
        decide (C.equality.rhs = sumScaled C.terms)))

/-- Generic semantic soundness of checked arithmetic composition. -/
theorem checkAgainst_sound
    (C : ArithmeticCertificate) (goal : FixedExpr)
    (hcheck : C.checkAgainst goal = true)
    (K : ℕ) (H : ℕ → ℕ → ℝ) (n j : ℕ)
    (hprem : ∀ t ∈ C.terms, 0 ≤ t.premise.eval K H n j) :
    0 ≤ goal.eval K H n j := by
  have h : multipliersNonnegative C.terms = true ∧
      C.equality.check = true ∧ C.equality.lhs = goal ∧
        C.equality.rhs = sumScaled C.terms := by
    simpa only [checkAgainst, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  rcases h with ⟨hmult, heq, hlhs, hrhs⟩
  have hsum : 0 ≤ (sumScaled C.terms).eval K H n j :=
    sumScaled_eval_nonneg C.terms K H n j
      (multipliersNonnegative_sound C.terms hmult) hprem
  have hrhsNonneg : 0 ≤ C.equality.rhs.eval K H n j := by
    rw [hrhs]
    exact hsum
  have hlhsNonneg : 0 ≤ C.equality.lhs.eval K H n j := by
    rw [C.equality.sound heq K H n j]
    exact hrhsNonneg
  rw [hlhs] at hlhsNonneg
  exact hlhsNonneg

/-- A positive control showing that the checker accepts the identity weighted
certificate for every expression. -/
def identityEquality (e : FixedExpr) : EqProof :=
  .trans (.symm (.oneMul e))
    (.symm (.addZero (.mul (.const 1) e)))

def identityCertificate (e : FixedExpr) : ArithmeticCertificate where
  terms := [⟨1, e⟩]
  equality := identityEquality e

@[simp] theorem identityCertificate_check (e : FixedExpr) :
    (identityCertificate e).checkAgainst e = true := by
  simp [identityCertificate, identityEquality, checkAgainst,
    multipliersNonnegative, EqProof.check, EqProof.lhs, EqProof.rhs, EqProof.endpoints, sumScaled]

end ArithmeticCertificate

end W9Certificate.Forward
