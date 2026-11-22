import SmollReemanian.StrongPNTWindowHarness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative Strong-PNT telescoping input

The semantic Strong-PNT handoff already reduces native RH to certified
post-W9 moment-window fits.  This file replaces a bare Boolean successor by a
quantitative margin recurrence with an explicit telescoping reserve.

The recurrence is deliberately stronger than `StrongPNTBernsteinContraction`:
it supplies a lower bound on the next fit margin instead of assuming the next
window.  A finite tail packet stores only a positive rational reserve.  Its
`Sound` predicate remains the visible analytic strong-PNT obligation; no prime
tail theorem is hidden in the data or in the checker.

No local Lean or Lake execution was performed.  External CI is the compiler
and axiom-audit judge.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

/-- Signed reserve left after enlarging the Strong-PNT approximation by its
certified error radius.  Nonnegativity is exactly `StrongPNTWindowFit`. -/
def strongPNTFitMargin (D : StrongPNTMomentEnclosure) (N : ℕ) : ℝ :=
  actualMomentWindowSlack N -
    actualMomentWindowCoeff N *
      (|D.approximation N + actualMomentWindowCenter N| + D.error N) ^ 2

/-- The existing window-fit condition is exactly nonnegativity of the signed
fit margin. -/
theorem strongPNTWindowFit_iff_margin_nonneg
    (D : StrongPNTMomentEnclosure) (N : ℕ) :
    StrongPNTWindowFit D N ↔ 0 ≤ strongPNTFitMargin D N := by
  unfold StrongPNTWindowFit strongPNTFitMargin
  constructor <;> intro h <;> linarith

/-- Remaining reserve at degree `N`.  Its first difference telescopes exactly. -/
def strongPNTReserve (A : ℝ) (N : ℕ) : ℝ :=
  A / ((N : ℝ) + 1)

/-- Summable one-step loss represented as an exact first difference. -/
def strongPNTTelescopingLoss (A : ℝ) (N : ℕ) : ℝ :=
  strongPNTReserve A N - strongPNTReserve A (N + 1)

/-- Quantitative non-circular tail target.  The next margin is bounded from the
current margin after subtracting an explicit telescoping loss. -/
def StrongPNTTelescopingContraction
    (D : StrongPNTMomentEnclosure) (start : ℕ) (A : ℝ) : Prop :=
  0 ≤ A ∧
  strongPNTReserve A start ≤ strongPNTFitMargin D start ∧
  ∀ N : ℕ, start ≤ N →
    strongPNTFitMargin D N - strongPNTTelescopingLoss A N ≤
      strongPNTFitMargin D (N + 1)

/-- A nonnegative reserve parameter gives a nonnegative residual reserve at
every degree. -/
theorem strongPNTReserve_nonneg
    (A : ℝ) (N : ℕ) (hA : 0 ≤ A) :
    0 ≤ strongPNTReserve A N := by
  unfold strongPNTReserve
  exact div_nonneg hA (by positivity)

/-- The quantitative recurrence preserves the exact residual reserve
`A / (N+1)` at every later degree. -/
theorem strongPNTFitMargin_lower_bound_of_telescoping
    (D : StrongPNTMomentEnclosure) (start : ℕ) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D start A) :
    ∀ N : ℕ, start ≤ N →
      strongPNTReserve A N ≤ strongPNTFitMargin D N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hcontract.2.1
  | succ N hN ih =>
      have hstep := hcontract.2.2 N hN
      unfold strongPNTTelescopingLoss at hstep
      linarith

/-- Every degree after the starting point fits its exact actual-moment energy
window. -/
theorem strongPNTWindowFit_of_telescoping
    (D : StrongPNTMomentEnclosure) (start : ℕ) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D start A)
    (N : ℕ) (hN : start ≤ N) :
    StrongPNTWindowFit D N := by
  apply (strongPNTWindowFit_iff_margin_nonneg D N).2
  have hreserve : 0 ≤ strongPNTReserve A N :=
    strongPNTReserve_nonneg A N hcontract.1
  have hlower : strongPNTReserve A N ≤ strongPNTFitMargin D N :=
    strongPNTFitMargin_lower_bound_of_telescoping D start A hcontract N hN
  exact hreserve.trans hlower

/-- Starting the quantitative recurrence at degree ten supplies every
post-W9 Strong-PNT fit. -/
theorem strongPNTAllWindowFits_of_telescopingFromTen
    (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    StrongPNTAllWindowFits D := by
  intro N hN
  exact strongPNTWindowFit_of_telescoping D 10 A hcontract N hN

/-- Quantitative Strong-PNT margin contraction closes literal native RH. -/
theorem nativeRH_of_strongPNTTelescopingFromTen
    (D : StrongPNTMomentEnclosure) (A : ℝ)
    (hcontract : StrongPNTTelescopingContraction D 10 A) :
    _root_.RiemannHypothesis := by
  exact nativeRH_of_strongPNTAllWindowFits D
    (strongPNTAllWindowFits_of_telescopingFromTen D A hcontract)

/-- Finite rational tail data.  The packet carries no theorem, real function,
or proof field. -/
structure StrongPNTTailPacket where
  reserveNumerator : ℕ
  reserveDenominator : ℕ
  deriving DecidableEq, Repr

namespace StrongPNTTailPacket

/-- Real reserve represented by the finite natural-number packet. -/
def reserve (C : StrongPNTTailPacket) : ℝ :=
  (C.reserveNumerator : ℝ) / (C.reserveDenominator : ℝ)

/-- Terminating structural checker: the rational representation must have a
strictly positive denominator. -/
def check (C : StrongPNTTailPacket) : Bool :=
  decide (0 < C.reserveDenominator)

@[simp] theorem check_eq_true_iff (C : StrongPNTTailPacket) :
    C.check = true ↔ 0 < C.reserveDenominator := by
  simp [check]

/-- Visible analytic meaning of one tail packet for a particular moment
enclosure.  This is the strong-PNT theorem still to be constructed; it is not a
field of the raw packet and is not checked by finite arithmetic alone. -/
def Sound (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure) : Prop :=
  strongPNTReserve C.reserve 10 ≤ strongPNTFitMargin D 10 ∧
  ∀ N : ℕ, 10 ≤ N →
    strongPNTFitMargin D N - strongPNTTelescopingLoss C.reserve N ≤
      strongPNTFitMargin D (N + 1)

/-- A structurally accepted packet plus its independently proved strong-PNT
soundness supplies the quantitative contraction. -/
theorem telescopingContraction_of_check
    (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    StrongPNTTelescopingContraction D 10 C.reserve := by
  have hdenNat : 0 < C.reserveDenominator :=
    (check_eq_true_iff C).mp hcheck
  have hden : (0 : ℝ) < (C.reserveDenominator : ℝ) :=
    Nat.cast_pos.mpr hdenNat
  have hnum : (0 : ℝ) ≤ (C.reserveNumerator : ℝ) :=
    Nat.cast_nonneg C.reserveNumerator
  have hreserve : 0 ≤ C.reserve := by
    exact div_nonneg hnum hden.le
  exact ⟨hreserve, hsound.1, hsound.2⟩

/-- Checked finite tail input reaches native RH once its explicit analytic
`Sound` obligation has been discharged. -/
theorem nativeRH_of_checkedTailPacket
    (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    _root_.RiemannHypothesis := by
  exact nativeRH_of_strongPNTTelescopingFromTen D C.reserve
    (telescopingContraction_of_check C D hcheck hsound)

/-- Positive control for the terminating structural checker. -/
def unitReserve : StrongPNTTailPacket := ⟨1, 1⟩

@[simp] theorem unitReserve_check : unitReserve.check = true := by
  decide

/-- Negative control: a zero denominator is rejected. -/
def rejectedZeroDenominator : StrongPNTTailPacket := ⟨1, 0⟩

@[simp] theorem rejectedZeroDenominator_check :
    rejectedZeroDenominator.check = false := by
  decide

end StrongPNTTailPacket

end SmollReemanian
