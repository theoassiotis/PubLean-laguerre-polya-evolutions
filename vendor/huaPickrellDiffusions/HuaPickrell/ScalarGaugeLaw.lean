module

public import HuaPickrell.ScalarGaugeEulerComparison
public import HuaPickrell.Prerequisites
import Mathlib.Tactic

/-! The Gaussian bridge formula is the transition density of the actual affine SDE. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace HuaPickrell.ScalarGauge

open ScalarGaugeEuler ScalarGaugeEulerLimit

private theorem likelihood_has_uniform_square_bound (c d u : ℝ) (T : Time) (hT : 0 < T)
    (D : BrownianBasis 1 WienerPath wienerMeasure) (m : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (logLikelihood (beta c d) (D.B 0) u T m w) ^ 2) ∂wienerMeasure) ≤
      ENNReal.ofReal (Real.exp ((T : ℝ) * driftBound c d ^ 2 / 2)) := by
  let h : Time := T / (m + 1)
  have hh : 0 < h := div_pos hT (by positivity)
  have hStep := lintegral_likelihoodChain_sq_le (continuous_beta c d).measurable D h hh u
    (abs_beta_le c d) (m + 1)
  have hE : ((m + 1 : ℕ) : ℝ) * (h : ℝ) = (T : ℝ) := by
    have hEt : ((m + 1 : ℕ) : Time) * h = T := euler_horizon T m
    exact_mod_cast hEt
  rw [hE] at hStep
  refine (lintegral_congr_ae ?_).trans_le hStep
  filter_upwards [(D.brownian 0).eval_zero_ae_eq_zero] with w hw
  rw [show likelihoodChain (beta c d) D h u (m + 1) w =
      ENNReal.ofReal (Real.exp (logLikelihood (beta c d) (D.B 0) u T m w)) from
    likelihoodChain_eq_logLikelihood D (beta c d) u T m w hw,
    ENNReal.ofReal_pow (Real.exp_nonneg _)]

private theorem integral_scalarEuler_tendsto (c d x : ℝ) (T : Time)
    (D : BrownianBasis 1 WienerPath wienerMeasure) (X : Time → WienerPath → ℝ)
    (hX : IsScalarSolution (fun z => c * z + d) D x X) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∫ w, f (scalarEuler (beta c d) D (T / (m + 1))
      (Real.arsinh x) (m + 1) w) ∂wienerMeasure) atTop
      (𝓝 (∫ w, f (Real.arsinh (X T w)) ∂wienerMeasure)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro m
    exact (f.continuous.measurable.comp ((measurable_scalarEuler_at
      (continuous_beta c d).measurable D (T / (m + 1)) (Real.arsinh x) (m + 1)).mono
        (D.filtration.le _) le_rfl)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · filter_upwards [exactEuler_tendsto_additive D c d x X hX T] with w hw
    have hfun : (fun m : ℕ => scalarEuler (beta c d) D (T / (m + 1))
        (Real.arsinh x) (m + 1) w) =
        (fun m : ℕ => (AdditiveEuler.iterate (ScalarEndpoint.additiveDrift c d) (T / (m + 1))
          (fun _ => Real.arsinh x) (fun u i => Real.sqrt 2 * D.B i u w) (m + 1)) 0) :=
      funext fun m => scalarEuler_eq_iterate D c d _ _ _ w
    rw [← hfun] at hw
    exact (f.continuous.tendsto _).comp hw

/-- Equality of the actual scalar SDE's additive-coordinate marginal and
the Gaussian gauge expectation on the canonical Wiener space. -/
theorem weighted_tests_of_actual_affine (c d x : ℝ) (T : Time) (hT : 0 < T)
    (X : Time → WienerPath → ℝ)
    (hX : IsScalarSolution (fun z => c * z + d) (scaledWienerBasis T hT) x X)
    (f : ℝ →ᵇ ℝ) :
    (∫ w, f (Real.arsinh (X T w)) ∂wienerMeasure) =
      ∫ w, freeGaugeWeight c d T (Real.arsinh x) w *
        f (freeEndpoint T (Real.arsinh x) w) ∂wienerMeasure := by
  let D := scaledWienerBasis T hT
  let u := Real.arsinh x
  let ψ := fun w => f (freeEndpoint T u w)
  let A := fun m : ℕ => ∫ w,
    f (scalarEuler (beta c d) D (T / (m + 1)) u (m + 1) w) ∂wienerMeasure
  let W := fun m : ℕ => ∫ w, ψ w * Real.exp (logLikelihood (beta c d) (D.B 0) u T m w) ∂wienerMeasure
  obtain ⟨C, hC⟩ := exists_nat_ge (driftBound c d)
  have hF (z : ℝ) : deriv (primitive c d) z = beta c d z / 2 :=
    (hasDerivAt_primitive c d z).deriv
  have h₁ (z : ℝ) : ‖beta c d z‖ ≤ ((C : ℝ≥0) : ℝ) := by
    rw [Real.norm_eq_abs, NNReal.coe_natCast]
    exact (abs_beta_le c d z).trans hC
  have h₂ (z : ℝ) : ‖deriv (beta c d) z‖ ≤ ((C : ℝ≥0) : ℝ) := by
    rw [Real.norm_eq_abs, (hasDerivAt_beta c d z).deriv, NNReal.coe_natCast]
    exact (abs_betaDerivative_le c d z).trans hC
  have hψ : AEStronglyMeasurable ψ wienerMeasure :=
    (f.continuous.measurable.comp (measurable_freeEndpoint T u)).aestronglyMeasurable
  have hW := (likelihood_integral_bounded_payoff_tendsto (D.brownian 0) D.filtration (D.adapted 0)
    (D.coordinateIncrementIndependent 0) (beta c d) (primitive c d) (contDiff_primitive_two c d)
    hF C C h₁ h₂ u T _ (likelihood_has_uniform_square_bound c d u T hT D) ψ hψ ‖f‖₊
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)).2
  have hWL : Tendsto W atTop (𝓝 (∫ w, freeGaugeWeight c d T u w * ψ w ∂wienerMeasure)) := by
    have he : (∫ w, ψ w * Real.exp (gaugeLog (beta c d) (primitive c d) (D.B 0) u T w)
        ∂wienerMeasure) = ∫ w, freeGaugeWeight c d T u w * ψ w ∂wienerMeasure := by
      apply integral_congr_ae
      filter_upwards with w
      change ψ w * Real.exp (gaugeLog (beta c d) (primitive c d) (scaledWiener T) u T w) = _
      rw [exp_gaugeLog_eq_freeGaugeWeight c d u T hT, mul_comm]
    exact he ▸ hW
  have hAL : Tendsto A atTop (𝓝 (∫ w, f (Real.arsinh (X T w)) ∂wienerMeasure)) :=
    integral_scalarEuler_tendsto c d x T D X hX f
  have hAW : A = W := by
    funext m
    let h : Time := T / (m + 1)
    have hh : 0 < h := div_pos hT (by positivity)
    have hEq := integral_realLikelihoodChain_terminal (continuous_beta c d).measurable
      D h hh u (m + 1) f f.continuous
    change (∫ w, f (scalarEuler (beta c d) D h u (m + 1) w) ∂wienerMeasure) = _
    rw [← hEq]
    apply integral_congr_ae
    filter_upwards [(D.brownian 0).eval_zero_ae_eq_zero] with w hw
    have he : freeWalk D h u (m + 1) w = freeEndpoint T u w := by
      change u + Real.sqrt 2 * (D.B 0 (((m + 1 : ℕ) : Time) * h) w - D.B 0 0 w) = _
      rw [show ((m + 1 : ℕ) : Time) * h = T from euler_horizon T m, hw, sub_zero]
      exact sqrt_scaledWiener_eq_freeEndpoint T hT u w
    unfold realLikelihoodChain
    rw [likelihoodChain_eq_logLikelihood D (beta c d) u T m w hw, he,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]
  rw [hAW] at hAL
  exact tendsto_nhds_unique hAL hWL

/-- The exact Gaussian-bridge formula is the Lebesgue transition density of
the canonical affine diffusion at all positive times. -/
theorem affine_kernel_eq_density (c d : ℝ) (T : Time) (hT : 0 < T) (x : ℝ) :
    (ScalarEndpoint.semigroup c d).kernel T x =
      volume.withDensity (fun y => ENNReal.ofReal (density c d T x y)) := by
  let D := scaledWienerBasis T hT
  obtain ⟨X, hX, _⟩ := exists_unique_scalarSolution_affine D c d x
  exact scalarKernel_eq_density_of_weighted_tests c d x T hT D X hX
    (weighted_tests_of_actual_affine c d x T hT X hX)

universe u

/-- Actual strong affine scalar diffusions with the exact positive transition
density, on every supplied Brownian basis in the given universe. -/
theorem isScalarDiffusion_affine (c d : ℝ) :
    IsScalarDiffusion.{u} (fun z => c * z + d) (ScalarEndpoint.semigroup c d) (density c d) :=
  isScalarDiffusion_of_affine_gauge_kernels c d (affine_kernel_eq_density c d)

theorem isScalarDiffusion_primal (s : ℂ) (n : ℕ) :
    IsScalarDiffusion.{u} (drift s n)
      (ScalarEndpoint.semigroup (primalSlope s n) (primalIntercept s)) (primalDensity s n) :=
  isScalarDiffusion_affine _ _

theorem isScalarDiffusion_dual (s : ℂ) (n : ℕ) :
    IsScalarDiffusion.{u} (dualDrift s n)
      (ScalarEndpoint.semigroup (dualSlope s n) (dualIntercept s)) (dualDensity s n) := by
  have hb : dualDrift s n = fun z => dualSlope s n * z + dualIntercept s := by
    funext z
    unfold dualDrift dualSlope dualIntercept
    ring
  rw [hb]
  exact isScalarDiffusion_affine _ _

 
theorem scalarDiffusionInput : ScalarDiffusionInput.{u} := fun s n _ =>
  ⟨⟨_, _, isScalarDiffusion_primal s n⟩, ⟨_, _, isScalarDiffusion_dual s n⟩⟩

end HuaPickrell.ScalarGauge
