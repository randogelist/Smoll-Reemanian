import SmollReemanian.StrongPNTPositiveHeightBridge
import SmollReemanian.StrongPNTFiniteHeightRateSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite W9 rate block from the Platt--Trudgian height theorem

The published rigorous computation verifies the critical line for every
positive-ordinate zeta zero through height `3000175332800`.  This file does not
postulate or prove that literature theorem.  It names the exact semantic input
and derives the finite block of moving-W9 rate levels that would follow from a
source-matched proof of it.

The exact maximal integer rate level is

    floor ((4 * H^2 - 1) / 2)
      = 18002104055083181511679999.

Only source-matched external CI may compile and audit this adapter.  The
literature statement remains an explicit premise.
-/

set_option autoImplicit false
noncomputable section

namespace SmollReemanian

open RH_HilbertLimit

/-- Exact height in Platt--Trudgian's finite verification theorem. -/
def plattTrudgianHeight : ℝ := 3000175332800

/-- Largest integer `k` whose moving-W9 budget is closed by that height. -/
def plattTrudgianRateMax : ℕ := 18002104055083181511679999

/-- The exact literature statement, kept as a visible semantic proposition. -/
def PlattTrudgianHeightStatement : Prop :=
  PositiveZetaZerosCriticalThrough plattTrudgianHeight

/-- The exact published height would provide every finite-height rate
certificate through `plattTrudgianRateMax`. -/
theorem finiteHeightRateCertificate_of_plattTrudgian
    (hPT : PlattTrudgianHeightStatement)
    (k : ℕ) (hk : k ≤ plattTrudgianRateMax) :
    FiniteHeightRateCertificate k := by
  refine ⟨plattTrudgianHeight, ?_, ?_,
    xiZerosCriticalThrough_of_positiveZeta hPT⟩
  · norm_num [plattTrudgianHeight]
  · have hkR : (k : ℝ) ≤ (plattTrudgianRateMax : ℝ) := by
      exact_mod_cast hk
    norm_num [plattTrudgianHeight, plattTrudgianRateMax] at hkR ⊢
    linarith

/-- Hence the published finite verification, once admitted by a matched proof,
would give rate `1 + 1/k` throughout the exact finite block. -/
theorem spectralRadius_le_one_add_inv_of_plattTrudgian
    (hPT : PlattTrudgianHeightStatement)
    (k : ℕ) (hkpos : 0 < k) (hk : k ≤ plattTrudgianRateMax) :
    spectralRadius canonicalNode ≤ 1 + (1 : ℝ) / k :=
  spectralRadius_le_one_add_inv_of_finiteHeightRateCertificate
    k hkpos (finiteHeightRateCertificate_of_plattTrudgian hPT k hk)

end SmollReemanian
