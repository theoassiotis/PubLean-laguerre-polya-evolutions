module

public import HuaPickrell.ScalarGaugeDerivative
public import HuaPickrell.ScalarEndpoint
public import HuaPickrell.ScalarReversal
public import HuaPickrell.ScalarIntertwining
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The scalar analytic hypotheses in the proof of Theorem 5.1, conditional
on identification of the affine gauge kernels with the actual scalar SDEs. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HuaPickrell.ScalarGauge

universe u v

/-- Positive-time continuous nonnegative Lebesgue densities of the same
scalar semigroup are equal pointwise. -/
theorem positive_time_density_eq_of_common_semigroup {b b' : ℝ → ℝ} {S : MarkovSemigroup ℝ}
    {p q : TransitionDensity} (hp : IsScalarDiffusion.{u} b S p) (hq : IsScalarDiffusion.{v} b' S q)
    {t : Time} (ht : 0 < t) (x y : ℝ) : p t x y = q t x y := by
  have hpC : Continuous (p t x) := (hp.2.1 t ht).comp (continuous_const.prodMk continuous_id)
  have hqC : Continuous (q t x) := (hq.2.1 t ht).comp (continuous_const.prodMk continuous_id)
  have hK := ((hp.2.2 t ht x).2).symm.trans (hq.2.2 t ht x).2
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    hpC.measurable.ennreal_ofReal.aemeasurable
    hqC.measurable.ennreal_ofReal.aemeasurable).mp hK
  have hReal : p t x =ᵐ[volume] q t x := by
    filter_upwards [hAE] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff ((hp.2.2 t ht x).1 z) ((hq.2.2 t ht x).1 z)).mp hz
  exact congrFun (Measure.eq_of_ae_eq hReal hpC hqC) y

/-- The exact scalar analytic package for the two finite primal densities and
the level-(n+1) dual density in Theorem 5.1. -/
theorem scalarAnalyticInput_of_affineGauge
    (hAffine : ∀ c d : ℝ,
      IsScalarDiffusion.{u} (fun z => c * z + d) (ScalarEndpoint.semigroup c d) (density c d)) :
    ScalarAnalyticInput.{u} := by
  intro s n _ U V upper primal hUpper hPrimal
  let U₀ := ScalarEndpoint.semigroup (primalSlope s (n + 1)) (primalIntercept s)
  let V₀ := ScalarEndpoint.semigroup (primalSlope s n) (primalIntercept s)
  let Q := ScalarEndpoint.semigroup (dualSlope s (n + 1)) (dualIntercept s)
  let q := dualDensity s (n + 1)
  have hU₀ : IsScalarDiffusion.{u} (drift s (n + 1)) U₀ (primalDensity s (n + 1)) :=
    hAffine _ _
  have hV₀ : IsScalarDiffusion.{u} (drift s n) V₀ (primalDensity s n) :=
    hAffine _ _
  have hQ : IsScalarDiffusion.{u} (dualDrift s (n + 1)) Q q := by
    rw [dualDrift_eq_affine]
    exact hAffine _ _
  have hU : U = U₀ := ScalarEndpoint.semigroup_eq_of_isScalarDiffusion _ _ hUpper
  have hV : V = V₀ := ScalarEndpoint.semigroup_eq_of_isScalarDiffusion _ _ hPrimal
  have hUpper₀ : IsScalarDiffusion.{u} (drift s (n + 1)) U₀ upper := hU ▸ hUpper
  have hPrimal₀ : IsScalarDiffusion.{u} (drift s n) V₀ primal := hV ▸ hPrimal
  have hUpperTime (t : Time) (ht : 0 < t) : upper t = primalDensity s (n + 1) t :=
    funext fun x => funext fun y => positive_time_density_eq_of_common_semigroup hUpper₀ hU₀ ht x y
  have hPrimalTime (t : Time) (ht : 0 < t) : primal t = primalDensity s n t :=
    funext fun x => funext fun y => positive_time_density_eq_of_common_semigroup hPrimal₀ hV₀ ht x y
  refine ⟨Q, q, hQ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht x y
    rw [hPrimalTime t ht]
    exact primalDensity_scalarDoob s n t ht x y
  · intro t ht x y
    rw [hUpperTime t ht]
    exact (hasDerivAt_density_start (primalSlope s (n + 1)) (primalIntercept s) ht x y).differentiableAt
  · intro t ht
    rw [hUpperTime t ht]
    change Continuous (fun p : ℝ × ℝ =>
      -deriv (fun z => density (primalSlope s (n + 1)) (primalIntercept s) t z p.2) p.1)
    exact (continuous_deriv_density_start (primalSlope s (n + 1)) (primalIntercept s) ht).neg
  · intro t ht a b
    rw [hUpperTime t ht]
    simpa only [RawIntertwining.negativeStartDerivative, norm_neg, primalDensity] using
      density_startDerivative_envelope (primalSlope s (n + 1)) (primalIntercept s) ht a b
  · exact ScalarReversal.scalarCDFDuality_of_isScalarDiffusion s (n + 1) U Q upper q
      (ScalarEndpoint.isScalarDiffusion_primal_changeUniverse hUpper)
      (ScalarEndpoint.isScalarDiffusion_dual_changeUniverse hQ)
  · intro t _ x y
    exact dualDensity_speed_balance s (n + 1) t x y

end HuaPickrell.ScalarGauge
