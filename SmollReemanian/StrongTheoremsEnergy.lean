import SmollReemanian.ActualMomentEnergyWindow
import SmollReemanian.StrongPNTWindowHarness
import SmollReemanian.StrongPNTTelescoping

/-!
# Stable Bernstein-energy and Strong-PNT theorem batch

This facade groups the exact W9-seeded energy equivalences and the semantic
Strong-PNT handoff.  Every all-order contraction, fit, and packet-soundness
premise remains visible in the theorem type.

Only source-matched external CI may compile and audit these declarations.
Local Lean and Lake execution remain forbidden.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian
namespace StrongTheorems
namespace Energy

open RH_HilbertLimit

/-- A positive uniform bound on every actual Bernstein energy implies literal
Mathlib RH. -/
theorem uniformEnergyImpliesRH
    (M : ℝ) (hM : 0 < M)
    (hE : ∀ n : ℕ,
      bernsteinEnergy actualNormalizedMoment n ≤ M) :
    _root_.RiemannHypothesis :=
  BERNSTEIN_UNIFORM_ENERGY_IMPLIES_RH M hM hE

/-- Existence of an all-degree uniform actual-energy bound is exactly RH. -/
theorem uniformEnergyIffRH :
    (∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, bernsteinEnergy actualNormalizedMoment n ≤ M) ↔
      _root_.RiemannHypothesis :=
  BERNSTEIN_UNIFORM_ENERGY_IFF_NATIVE_RH

/-- W9 supplies every explicit cap-one energy window through degree nine. -/
theorem w9EnergyWindowsThroughNine
    (N : ℕ) (hN : N ≤ 9) :
    ActualMomentEnergyWindow N :=
  actualMomentEnergyWindow_through_nine N hN

/-- All explicit post-W9 windows are equivalent to literal native RH. -/
theorem postW9EnergyWindowsIffRH :
    (∀ N : ℕ, 10 ≤ N → ActualMomentEnergyWindow N) ↔
      _root_.RiemannHypothesis :=
  ACTUAL_MOMENT_ENERGY_WINDOWS_FROM_TEN_IFF_NATIVE_RH

/-- The single W9-seeded scalar successor statement is itself equivalent to
literal native RH. -/
theorem energyStepFromNineIffRH :
    ActualMomentEnergyStepFromNine ↔ _root_.RiemannHypothesis :=
  ACTUAL_MOMENT_ENERGY_STEP_FROM_NINE_IFF_NATIVE_RH

/-- One certified Strong-PNT moment fit yields the literal energy window at
the same degree. -/
theorem strongPNTFitGivesEnergyWindow
    (D : StrongPNTMomentEnclosure) (N : ℕ)
    (hfit : StrongPNTWindowFit D N) :
    ActualMomentEnergyWindow N :=
  actualMomentEnergyWindow_of_strongPNTWindowFit D N hfit

/-- A semantic Strong-PNT contraction supplies the exact W9-seeded successor
obligation. -/
theorem strongPNTContractionGivesEnergyStep
    (D : StrongPNTMomentEnclosure)
    (hcontract : StrongPNTBernsteinContraction D) :
    ActualMomentEnergyStepFromNine :=
  actualMomentEnergyStepFromNine_of_strongPNTBernsteinContraction
    D hcontract

/-- Uniform post-W9 Strong-PNT fits close literal native RH. -/
theorem allStrongPNTFitsGiveRH
    (D : StrongPNTMomentEnclosure)
    (hfits : StrongPNTAllWindowFits D) :
    _root_.RiemannHypothesis :=
  nativeRH_of_strongPNTAllWindowFits D hfits

/-- A checked quantitative tail packet closes RH only together with its
separate semantic soundness proof. -/
theorem checkedTailPacketGivesRH
    (C : StrongPNTTailPacket) (D : StrongPNTMomentEnclosure)
    (hcheck : C.check = true) (hsound : C.Sound D) :
    _root_.RiemannHypothesis :=
  C.nativeRH_of_checkedTailPacket D hcheck hsound

end Energy
end StrongTheorems
end SmollReemanian
