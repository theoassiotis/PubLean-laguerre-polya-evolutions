module

public import HuaPickrell.ScalarGaugeScaling
public import HuaPickrell.ScalarGaugeBounds
public import HuaPickrell.ScalarGaugeWeightMeasurable
public import HuaPickrell.ScalarGaugeFixedEuler
public import HuaPickrell.ScalarMomentLaws
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic

/-! Equality of the affine scalar law and the Gaussian bridge density. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace HuaPickrell.ScalarGauge

/-- Equality on bounded continuous tests identifies the exact affine
Markov kernel via the Gaussian bridge disintegration and the Lamperti Jacobian. -/
theorem scalarKernel_eq_density_of_weighted_tests (c d x : ℝ) (T : Time) (hT : 0 < T)
    (D : BrownianBasis 1 WienerPath wienerMeasure) (X : Time → WienerPath → ℝ)
    (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (hTest : ∀ f : ℝ →ᵇ ℝ,
      (∫ w, f (Real.arsinh (X T w)) ∂wienerMeasure) =
        ∫ w, freeGaugeWeight c d T (Real.arsinh x) w *
          f (freeEndpoint T (Real.arsinh x) w) ∂wienerMeasure) :
    (ScalarEndpoint.semigroup c d).kernel T x =
      volume.withDensity (fun y => ENNReal.ofReal (density c d T x y)) := by
  let e := freeEndpoint T (Real.arsinh x)
  let W := freeGaugeWeight c d T (Real.arsinh x)
  let η := wienerMeasure.withDensity (fun w => ENNReal.ofReal (W w))
  let ν : Measure ℝ := volume.withDensity
    (fun y => ENNReal.ofReal (additiveDensity c d T (Real.arsinh x) y))
  let Y := fun w => Real.arsinh (X T w)
  have hY : Measurable Y := Real.continuous_arsinh.measurable.comp
    ((hX.adapted T).mono (D.filtration.le T)).measurable
  have he : Measurable e := measurable_freeEndpoint T _
  have hη : η.map e = ν := freeGauge_map_eq_additiveDensity c d T hT _
  let : IsFiniteMeasure ν := ⟨by
    change (volume.withDensity (fun y => ENNReal.ofReal (additiveDensity c d T (Real.arsinh x) y))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_additiveDensity c d hT _)
        (Eventually.of_forall fun y => (additiveDensity_pos c d hT _ y).le)]
    exact ENNReal.ofReal_lt_top⟩
  have hm : wienerMeasure.map Y = ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let g := f.toBoundedContinuousFunction
    change (∫ y, g y ∂wienerMeasure.map Y) = ∫ y, g y ∂ν
    rw [integral_map hY.aemeasurable g.continuous.aestronglyMeasurable, hTest, ← hη,
      integral_map he.aemeasurable g.continuous.aestronglyMeasurable]
    unfold η
    rw [integral_withDensity_eq_integral_toReal_smul
      ((freeGaugeWeight_measurable c d T _).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with w
    rw [ENNReal.toReal_ofReal (freeGaugeWeight_pos c d T _ w).le, smul_eq_mul]
  have hXLaw := ScalarMoments.hasLaw_of_scalar_transitionLaw D _ _ x X hX
    (ScalarEndpoint.hasTransitionLaw D c d x X hX) T
  rw [← hXLaw.map_eq, ← map_additiveDensity_sinh, ← show ν.map Real.sinh = _ from rfl, ← hm,
    Measure.map_map Real.continuous_sinh.measurable hY]
  congr 1
  funext w
  exact (Real.sinh_arsinh (X T w)).symm

universe u

theorem isScalarDiffusion_of_affine_gauge_kernels (c d : ℝ)
    (hk : ∀ (T : Time), 0 < T → ∀ x : ℝ,
      (ScalarEndpoint.semigroup c d).kernel T x =
        volume.withDensity (fun y => ENNReal.ofReal (density c d T x y))) :
    IsScalarDiffusion.{u} (fun z => c * z + d) (ScalarEndpoint.semigroup c d) (density c d) := by
  refine ⟨?_, fun T _ => continuous_density c d T,
    fun T hT x => ⟨fun y => (density_pos c d hT x y).le, hk T hT x⟩⟩
  intro Ω m μ hμ D x
  exact ScalarEndpoint.exists_unique_scalarSolution_with_transition D c d x

/-- The exact uniform Euler endpoint of an actual affine path converges almost surely
in its additive coordinate. -/
theorem exactEuler_tendsto_additive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) (T : Time) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ =>
      (AdditiveEuler.iterate (ScalarEndpoint.additiveDrift c d) (T / (m + 1))
        (fun _ => Real.arsinh x) (fun u i => Real.sqrt 2 * D.B i u ω) (m + 1)) 0)
      atTop (𝓝 (Real.arsinh (X T ω))) := by
  have hA := ScalarMoments.affine_arsinh_ambient D c d x X hX
  obtain ⟨L, hL⟩ := ScalarEndpoint.exists_lipschitz_additiveDrift c d
  filter_upwards [hA.continuous, hA.equation] with ω hc he
  let Y : Time → Fin 1 → ℝ := fun u _ => Real.arsinh (X u ω)
  let W : Time → Fin 1 → ℝ := fun u i => Real.sqrt 2 * D.B i u ω
  let b := ScalarEndpoint.additiveDrift c d
  have hY : AdditiveEuler.IsSolutionOn b (fun _ => Real.arsinh x) W Y T := by
    refine ⟨hc, fun t ht => ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    have hF : Continuous (fun r : ℝ => b (Y r.toNNReal)) :=
      hL.continuous.comp (hc.comp continuous_real_toNNReal)
    have hp := (ContinuousLinearMap.proj i : (Fin 1 → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hF.intervalIntegrable (μ := volume) 0 (t : ℝ))
    change (∫ r in (0 : ℝ)..(t : ℝ), b (Y r.toNNReal) i) =
      (∫ r in (0 : ℝ)..(t : ℝ), b (Y r.toNNReal)) i at hp
    change _ = _ + (W t i - W 0 i) + _
    rw [← hp, intervalIntegral.integral_of_le t.coe_nonneg]
    change Y t i = Real.arsinh x + (Real.sqrt 2 * D.B i t ω - Real.sqrt 2 * D.B i 0 ω) + _
    rw [← mul_sub]
    exact he t i
  exact ((continuous_apply 0).tendsto (Y T)).comp (tendsto_exactEuler hY hL)

end HuaPickrell.ScalarGauge
