import SmollReemanian.StrongPNTXiLogDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# All-order prime/archimedean bridge for the actual theta moments

This module composes the passing completed-xi logarithmic-derivative identity
with the literal square-root theta coordinate.  It then transports the local
identity through every iterated derivative at `z = 1` and into the already
verified Taylor series from `z = 1` to the moment center `z = 0`.

No finite Taylor remainder, Bernstein contraction, packet schedule, or RH
witness is claimed here.  Only authorized source-matched external CI may
compile and audit this source.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace SmollReemanian

open RH_HilbertLimit

/-- The xi-coordinate underlying the literal theta function. -/
def shiftedXiCoordinate (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) + Complex.sqrt z

/-- The principal-square-root Jacobian on its slit plane. -/
def sqrtJacobian (z : ℂ) : ℂ :=
  z ^ (-1 / 2 : ℂ) / 2

/-- The pole-free prime plus archimedean model for the xi logarithmic derivative. -/
def xiPrimeArchimedeanBridge (s : ℂ) : ℂ :=
  1 / s + logDeriv Complex.Gammaℝ s - regularizedPrimeLogDerivative s

/-- The centered xi derivative at the square-root coordinate. -/
theorem centeredXi_hasDerivAt_sqrtCoordinate (z : ℂ) :
    HasDerivAt AWPIRH.centeredXi
      (deriv AWPIRH.xi (shiftedXiCoordinate z)) (Complex.sqrt z) := by
  have hinner :
      HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) + w) 1 (Complex.sqrt z) := by
    simpa using
      ((hasDerivAt_id (Complex.sqrt z)).const_add (1 / 2 : ℂ))
  have houter :
      HasDerivAt AWPIRH.xi
        (deriv AWPIRH.xi (shiftedXiCoordinate z))
        (shiftedXiCoordinate z) :=
    (AWPIRH.xi_differentiable (shiftedXiCoordinate z)).hasDerivAt
  have hcomp := houter.comp (Complex.sqrt z) hinner
  change HasDerivAt
    (fun w : ℂ => AWPIRH.xi ((1 / 2 : ℂ) + w))
    (deriv AWPIRH.xi (shiftedXiCoordinate z)) (Complex.sqrt z)
  simpa only [Function.comp_def, mul_one, AWPIRH.centeredXi,
    shiftedXiCoordinate] using hcomp

/-- Exact derivative of the literal theta function throughout the square-root
slit plane. -/
theorem theta_hasDerivAt_of_mem_slitPlane {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt AWPIRH.theta
      (deriv AWPIRH.xi (shiftedXiCoordinate z) * sqrtJacobian z) z := by
  have houter := centeredXi_hasDerivAt_sqrtCoordinate z
  have hinner := Complex.hasDerivAt_sqrt hz
  have hcomp := houter.comp z hinner
  change HasDerivAt
    (fun w : ℂ => AWPIRH.centeredXi (Complex.sqrt w))
    (deriv AWPIRH.xi (shiftedXiCoordinate z) * sqrtJacobian z) z
  simpa only [Function.comp_def, AWPIRH.theta, sqrtJacobian] using hcomp

/-- Pointwise theta/xi logarithmic-derivative identity on the slit plane. -/
theorem actualLogDerivative_eq_sqrtJacobian_mul_xiLogDerivative
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    actualLogDerivative z =
      sqrtJacobian z * logDeriv AWPIRH.xi (shiftedXiCoordinate z) := by
  unfold actualLogDerivative
  rw [(theta_hasDerivAt_of_mem_slitPlane hz).deriv, logDeriv_apply]
  change
    (deriv AWPIRH.xi (shiftedXiCoordinate z) * sqrtJacobian z) /
        AWPIRH.xi (shiftedXiCoordinate z) =
      sqrtJacobian z *
        (deriv AWPIRH.xi (shiftedXiCoordinate z) /
          AWPIRH.xi (shiftedXiCoordinate z))
  ring

/-- The theta/xi logarithmic-derivative identity holds as a germ at `z = 1`. -/
theorem actualLogDerivative_eq_sqrtJacobian_mul_xiLogDerivative_eventually_one :
    actualLogDerivative =ᶠ[𝓝 (1 : ℂ)]
      (fun z : ℂ =>
        sqrtJacobian z * logDeriv AWPIRH.xi (shiftedXiCoordinate z)) := by
  have hslit : Complex.slitPlane ∈ 𝓝 (1 : ℂ) :=
    Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num))
  filter_upwards [hslit] with z hz
  exact actualLogDerivative_eq_sqrtJacobian_mul_xiLogDerivative hz

/-- The square-root coordinate sends the germ at one to the xi germ at `3/2`. -/
theorem shiftedXiCoordinate_tendsto_one :
    Tendsto shiftedXiCoordinate (𝓝 (1 : ℂ)) (𝓝 (3 / 2 : ℂ)) := by
  have hconst :
      ContinuousAt (fun _ : ℂ => (1 / 2 : ℂ)) (1 : ℂ) :=
    continuousAt_const
  have hsum := hconst.add complexSqrt_hasDerivAt_one.continuousAt
  change Tendsto
    ((fun _ : ℂ => (1 / 2 : ℂ)) + Complex.sqrt)
    (𝓝 (1 : ℂ)) (𝓝 (3 / 2 : ℂ))
  convert hsum.tendsto using 1 <;> norm_num [Complex.sqrt_one]

/-- The completed-xi prime/archimedean identity holds as a germ at `s = 3/2`. -/
theorem xiLogDerivative_eq_primeArchimedean_eventually_threeHalves :
    logDeriv AWPIRH.xi =ᶠ[𝓝 (3 / 2 : ℂ)] xiPrimeArchimedeanBridge := by
  have hre : {s : ℂ | 0 < s.re} ∈ 𝓝 (3 / 2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have him : {s : ℂ | |s.im| < (13 / 2 : ℝ)} ∈ 𝓝 (3 / 2 : ℂ) :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by norm_num)
  filter_upwards [hre, him] with s hsre hsim
  simpa only [xiPrimeArchimedeanBridge] using
    xiLogDerivative_eq_archimedean_sub_regularized hsre hsim.le

/-- Pull the xi germ identity back through the literal theta coordinate. -/
theorem shiftedXiLogDerivative_eq_primeArchimedean_eventually_one :
    (fun z : ℂ => logDeriv AWPIRH.xi (shiftedXiCoordinate z)) =ᶠ[𝓝 (1 : ℂ)]
      (fun z : ℂ => xiPrimeArchimedeanBridge (shiftedXiCoordinate z)) := by
  have hcomp :=
    xiLogDerivative_eq_primeArchimedean_eventually_threeHalves.comp_tendsto
      shiftedXiCoordinate_tendsto_one
  simpa only [Function.comp_def] using hcomp

/-- Exact prime/archimedean model for the actual theta logarithmic derivative
as a germ at the shifted anchor. -/
theorem actualLogDerivative_eq_primeArchimedean_eventually_one :
    actualLogDerivative =ᶠ[𝓝 (1 : ℂ)]
      (fun z : ℂ =>
        sqrtJacobian z * xiPrimeArchimedeanBridge (shiftedXiCoordinate z)) := by
  filter_upwards
    [actualLogDerivative_eq_sqrtJacobian_mul_xiLogDerivative_eventually_one,
      shiftedXiLogDerivative_eq_primeArchimedean_eventually_one]
      with z htheta hxi
  exact htheta.trans (congrArg (fun w : ℂ => sqrtJacobian z * w) hxi)

/-- All derivative orders of the actual theta logarithmic derivative at one are
exactly those of the explicit prime/archimedean composite. -/
theorem actualLogDerivative_iteratedDeriv_one_eq_primeArchimedean
    (n : ℕ) :
    iteratedDeriv n actualLogDerivative (1 : ℂ) =
      iteratedDeriv n
        (fun z : ℂ =>
          sqrtJacobian z * xiPrimeArchimedeanBridge (shiftedXiCoordinate z))
        (1 : ℂ) :=
  actualLogDerivative_eq_primeArchimedean_eventually_one.iteratedDeriv_eq n

/-- Exact all-order Taylor transport from the prime/archimedean model at one
to every actual center derivative at zero. -/
theorem actualLogDerivative_primeArchimedean_shiftedTaylor_hasSum (n : ℕ) :
    HasSum
      (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ *
          ((-1 : ℂ) ^ m *
            iteratedDeriv (m + n)
              (fun z : ℂ =>
                sqrtJacobian z *
                  xiPrimeArchimedeanBridge (shiftedXiCoordinate z))
              (1 : ℂ)))
      (iteratedDeriv n actualLogDerivative 0) := by
  simpa only [actualLogDerivative_iteratedDeriv_one_eq_primeArchimedean] using
    actualLogDerivative_shiftedTaylor_hasSum n

end SmollReemanian
