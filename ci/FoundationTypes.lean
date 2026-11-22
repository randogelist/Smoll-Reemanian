import W9Certificate.Forward.StrictChecker

/-! Exact existing endpoints audited before any new SmollReemanian proof. -/

example : W9Certificate.check W9Certificate.w9 = true :=
  W9Certificate.w9_accepted

example (N j : ℕ) (hN : N ≤ 9) (hj : j ≤ N) :
    0 ≤ RH_HilbertLimit.actualWeight N j :=
  W9Certificate.actualWeight_nonneg N j hN hj

example (N : ℕ) (hN : N ≤ 9) : RH_HilbertLimit.actualVariation N = 1 :=
  W9Certificate.actualVariation_eq_one N hN

example (n : ℕ) (hn : n < 9) :
    RH_HilbertLimit.rowCancellation RH_HilbertLimit.actualNormalizedMoment n = 0 :=
  W9Certificate.cancellation_eq_zero n hn

example (K : ℕ) (H : ℕ → ℕ → ℝ)
    (hanchor : ∀ j : ℕ, H 8 j = 0)
    (hstep : W9Certificate.Forward.FluxStepFromEight K H) :
    _root_.RiemannHypothesis :=
  W9Certificate.Forward.nativeRH_of_anchor_and_step K H hanchor hstep

example (W : W9Certificate.Forward.ForwardWitness) (hcheck : W.check = true) :
    _root_.RiemannHypothesis :=
  W9Certificate.Forward.ForwardWitness.nativeRH_of_check W hcheck
