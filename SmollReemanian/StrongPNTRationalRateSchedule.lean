import SmollReemanian.StrongPNTRationalDiscreteSchedule
import RH_HilbertLimit.AnalyticClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cofinal rational exponential-rate packets

The existing rational mass packet controls one literal actual-xi Bernstein
variation once its finite canonical mass and nominal row are sound.  This file
adds only a terminating rational comparison

    target * k ^ degree <= (k + 1) ^ degree.

For positive `k`, that comparison says that the checked row has exponential
rate at most `1 + 1 / k`.  One sound packet at every positive integer rate
level therefore gives a cofinal subsequence of rooted variations tending to
one.  The already constructed ordinary root limit then forces its full limit
to be one and closes the existing native RH endpoint.

The all-rate packet family remains an explicit semantic input.  No packet,
actual zero certificate, nominal enclosure, or RH witness is constructed here.
Only source-matched external CI may compile and audit this source.  Local Lean,
Lake, native compiler execution, and local kernel audits are forbidden.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BigOperators

namespace SmollReemanian

open RH_HilbertLimit

namespace RationalMassPacket

/-- The existing packet check plus one finite rational exponential-rate check.
No proof-valued or real-function field is added to the raw packet. -/
def rateCheck (C : RationalMassPacket) (k : ℕ) : Bool :=
  decide
      (0 < k ∧
        k ≤ C.base.degree ∧
        C.base.target * (k : ℚ) ^ C.base.degree ≤
          ((k + 1 : ℕ) : ℚ) ^ C.base.degree) &&
    C.check

/-- Extract the literal finite arithmetic certified by `rateCheck`. -/
theorem rateCheck_numeric
    (C : RationalMassPacket) (k : ℕ)
    (hcheck : C.rateCheck k = true) :
    0 < k ∧
      k ≤ C.base.degree ∧
      C.base.target * (k : ℚ) ^ C.base.degree ≤
        ((k + 1 : ℕ) : ℚ) ^ C.base.degree := by
  have hpair :
      decide
          (0 < k ∧
            k ≤ C.base.degree ∧
            C.base.target * (k : ℚ) ^ C.base.degree ≤
              ((k + 1 : ℕ) : ℚ) ^ C.base.degree) = true ∧
        C.check = true := by
    simpa only [rateCheck, Bool.and_eq_true] using hcheck
  exact of_decide_eq_true hpair.1

/-- A successful rate check includes the existing W9 mass-packet check. -/
theorem rateCheck_base
    (C : RationalMassPacket) (k : ℕ)
    (hcheck : C.rateCheck k = true) :
    C.check = true := by
  have hpair :
      decide
          (0 < k ∧
            k ≤ C.base.degree ∧
            C.base.target * (k : ℚ) ^ C.base.degree ≤
              ((k + 1 : ℕ) : ℚ) ^ C.base.degree) = true ∧
        C.check = true := by
    simpa only [rateCheck, Bool.and_eq_true] using hcheck
  exact hpair.2

/-- The rational comparison is exactly a real geometric-rate upper bound. -/
theorem target_le_rate_pow
    (C : RationalMassPacket) (k : ℕ)
    (hcheck : C.rateCheck k = true) :
    (C.base.target : ℝ) ≤
      ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ C.base.degree) := by
  have hnum := C.rateCheck_numeric k hcheck
  have hkq : (0 : ℚ) < (k : ℚ) := by
    exact_mod_cast hnum.1
  have hkpow : (0 : ℚ) < (k : ℚ) ^ C.base.degree :=
    pow_pos hkq C.base.degree
  have hrat :
      C.base.target ≤
        (((k + 1 : ℕ) : ℚ) ^ C.base.degree) /
          ((k : ℚ) ^ C.base.degree) :=
    (le_div_iff₀ hkpow).2 hnum.2.2
  have hrat' :
      C.base.target ≤
        ((((k + 1 : ℕ) : ℚ) / (k : ℚ)) ^ C.base.degree) := by
    simpa only [div_pow] using hrat
  have hcast :
      (C.base.target : ℝ) ≤
        (((((((k + 1 : ℕ) : ℚ) / (k : ℚ)) ^ C.base.degree) : ℚ) : ℝ)) :=
    (Rat.cast_le (K := ℝ)).2 hrat'
  simpa using hcast

end RationalMassPacket

/-- Taking the positive real `n`th root preserves a geometric upper bound. -/
theorem rootScale_le_of_le_pow
    (V : ℕ → ℝ) (n : ℕ) (q : ℝ)
    (hn : 0 < n) (hV : 0 < V n) (hq : 0 < q)
    (hbound : V n ≤ q ^ n) :
    rootScale V n ≤ q := by
  rw [rootScale_eq_exp_logScale hV, ← Real.exp_log hq]
  apply Real.exp_le_exp.mpr
  unfold logScale
  have hlog : Real.log (V n) ≤ Real.log (q ^ n) :=
    Real.log_le_log hV hbound
  rw [Real.log_pow] at hlog
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ hnR).2
  simpa only [mul_comm] using hlog

/-- One sound accepted rate packet bounds the rooted literal actual variation. -/
theorem RationalMassPacket.actualRootScale_le_rate_of_check
    (C : RationalMassPacket) (k : ℕ) (s : Finset ActualPairIndex)
    (hMass : (C.massLower : ℝ) ≤
      ∑ i ∈ s, (canonicalNode i).re)
    (hNominal : C.base.NominalSound s)
    (hcheck : C.rateCheck k = true) :
    rootScale actualVariation C.base.degree ≤
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have hnum := C.rateCheck_numeric k hcheck
  have hbase : C.check = true := C.rateCheck_base k hcheck
  have hactual :
      actualVariation C.base.degree ≤ (C.base.target : ℝ) :=
    C.actualVariation_le_target_of_check s hMass hNominal hbase
  have htarget := C.target_le_rate_pow k hcheck
  have hbound :
      actualVariation C.base.degree ≤
        ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ C.base.degree) :=
    hactual.trans htarget
  have hdegree : 0 < C.base.degree :=
    lt_of_lt_of_le hnum.1 hnum.2.1
  have hvariationOne : (1 : ℝ) ≤ actualVariation C.base.degree :=
    one_le_rowVariation actualNormalizedMoment
      actualNormalizedMoment_zero_unconditional C.base.degree
  have hvariation : 0 < actualVariation C.base.degree :=
    zero_lt_one.trans_le hvariationOne
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hnum.1
  have hrate :
      (0 : ℝ) < (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    exact div_pos (by positivity) hkR
  exact rootScale_le_of_le_pow actualVariation C.base.degree
    (((k + 1 : ℕ) : ℝ) / (k : ℝ))
    hdegree hvariation hrate hbound

/-- One separately sound finite packet at every positive rational rate level.
The packet remains proof-free; the two actual-data soundness links are visible. -/
def DiscreteSoundRationalRatePackets : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ (C : RationalMassPacket) (s : Finset ActualPairIndex),
      C.rateCheck k = true ∧
      (C.massLower : ℝ) ≤ ∑ i ∈ s, (canonicalNode i).re ∧
      C.base.NominalSound s

/-- The all-rate family forces the already constructed ordinary root limit to
be one, hence closes the literal Mathlib Riemann hypothesis. -/
theorem nativeRH_of_discreteSoundRationalRatePackets
    (h : DiscreteSoundRationalRatePackets) :
    _root_.RiemannHypothesis := by
  obtain ⟨R, hR, hlim⟩ := canonical_actual_root_limit_exists
  have hRle : R ≤ 1 := by
    by_contra hnot
    have hRgt : 1 < R := lt_of_not_ge hnot
    let q : ℝ := (1 + R) / 2
    have hqOne : 1 < q := by
      dsimp [q]
      linarith
    have hqR : q < R := by
      dsimp [q]
      linarith
    have hevent :
        ∀ᶠ N in atTop, q < rootScale actualVariation N :=
      (tendsto_order.mp hlim).1 q hqR
    rcases eventually_atTop.mp hevent with ⟨N₀, hN₀⟩
    obtain ⟨k, hkpos, hN₀k, hsmall⟩ :=
      exists_discrete_precision_index N₀ (q - 1) (by linarith)
    obtain ⟨C, s, hcheck, hMass, hNominal⟩ := h k hkpos
    have hnum := C.rateCheck_numeric k hcheck
    have hN₀degree : N₀ ≤ C.base.degree :=
      hN₀k.trans hnum.2.1
    have hlate : q < rootScale actualVariation C.base.degree :=
      hN₀ C.base.degree hN₀degree
    have hroot :=
      C.actualRootScale_le_rate_of_check k s hMass hNominal hcheck
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hcastSucc : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
      norm_num [Nat.cast_add]
    have hrate :
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ q := by
      rw [hcastSucc]
      calc
        ((k : ℝ) + 1) / (k : ℝ) =
            1 + (1 : ℝ) / (k : ℝ) := by
          field_simp [ne_of_gt hkR]
        _ ≤ q := by linarith
    have hle : rootScale actualVariation C.base.degree ≤ q :=
      hroot.trans hrate
    exact (not_lt_of_ge hle) hlate
  have hReq : R = 1 := le_antisymm hRle hR
  have hrootOne :
      Tendsto (rootScale actualVariation) atTop (𝓝 1) := by
    simpa only [hReq] using hlim
  exact canonical_actual_root_one_iff_nativeRH.mp hrootOne

end SmollReemanian
