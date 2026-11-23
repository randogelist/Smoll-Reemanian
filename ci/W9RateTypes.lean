import SmollReemanian

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BigOperators
open SmollReemanian RH_HilbertLimit

example (C : RationalMassPacket) (k : ℕ)
    (hcheck : C.rateCheck k = true) :
    0 < k ∧
      k ≤ C.base.degree ∧
      C.base.target * (k : ℚ) ^ C.base.degree ≤
        ((k + 1 : ℕ) : ℚ) ^ C.base.degree :=
  C.rateCheck_numeric k hcheck

example (V : ℕ → ℝ) (n : ℕ) (q : ℝ)
    (hn : 0 < n) (hV : 0 < V n) (hq : 0 < q)
    (hbound : V n ≤ q ^ n) :
    rootScale V n ≤ q :=
  rootScale_le_of_le_pow V n q hn hV hq hbound

example (h : DiscreteSoundRationalRatePackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteSoundRationalRatePackets h

example (h : DiscreteCofinalOnLineCanonicalMass) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteCofinalOnLineCanonicalMass h

example (h : DiscreteSoundRationalOnLineMassPackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteSoundRationalOnLineMassPackets h

example (N : ℕ) :
    actualVariation N ≤ (85 / 84 : ℝ) ^ (N + 1) :=
  actualVariation_le_w9_global_rate N

example {H : ℝ} (hH : 1 ≤ H)
    (hpartial : XiZerosCriticalThrough H) :
    CanonicalHeightCone H :=
  canonicalHeightCone_of_partialRH hH hpartial

example (k : ℕ) (hk : 0 < k)
    (hcert : FiniteHeightRateCertificate k) :
    spectralRadius canonicalNode ≤ 1 + (1 : ℝ) / k :=
  spectralRadius_le_one_add_inv_of_finiteHeightRateCertificate k hk hcert

example (h : DiscreteFiniteHeightRateCertificates) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteFiniteHeightRateCertificates h

example (k : ℕ) (hkpos : 0 < k) (hk : k ≤ 84) :
    spectralRadius canonicalNode ≤ 1 + (1 : ℝ) / k :=
  w9_spectralRadius_le_one_add_inv k hkpos hk

example (C : RationalFiniteHeightRatePacket) (k : ℕ)
    (hcheck : C.checkAt k = true) (hsound : C.Sound) :
    FiniteHeightRateCertificate k :=
  C.finiteHeightRateCertificate_of_check k hcheck hsound

example (h : DiscreteSoundRationalFiniteHeightRatePackets) :
    _root_.RiemannHypothesis :=
  nativeRH_of_discreteSoundRationalFiniteHeightRatePackets h

example (hPT : PlattTrudgianHeightStatement)
    (k : ℕ) (hkpos : 0 < k) (hk : k ≤ plattTrudgianRateMax) :
    spectralRadius canonicalNode ≤ 1 + (1 : ℝ) / k :=
  spectralRadius_le_one_add_inv_of_plattTrudgian hPT k hkpos hk
