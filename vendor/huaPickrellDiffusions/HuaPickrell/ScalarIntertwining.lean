module

public import HuaPickrell.ScalarEndpoints
public import HuaPickrell.Intertwining
public import HuaPickrell.FiniteFeller
public import HuaPickrell.SpectralLinkUniformEscape
import Mathlib.Tactic

/-! The source's scalar inputs to Theorem 5.1, with the determinant positivity
supplied by the two actual finite-level transition laws. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ZeroAtInfty

namespace HuaPickrell

open RawIntertwining

universe u

theorem transitionDensity_integrable_mass {b : ℝ → ℝ} {S : MarkovSemigroup ℝ}
    {p : TransitionDensity} (hS : IsScalarDiffusion.{u} b S p)
    {t : Time} (ht : 0 < t) (x : ℝ) :
    Integrable (p t x) volume ∧ (∫ y, p t x y) = 1 := by
  obtain ⟨h₀, hd⟩ := hS.2.2 t ht x
  have hmeas := ((hS.2.1 t ht).comp (continuous_const.prodMk continuous_id :
    Continuous (fun y : ℝ => (x, y)))).measurable
  let _ := S.isMarkov t
  let _ : IsProbabilityMeasure (volume.withDensity (fun y => ENNReal.ofReal (p t x y))) :=
    hd ▸ (inferInstance : IsProbabilityMeasure (S.kernel t x))
  exact integrable_and_integral_one_of_probability_density volume (p t x) hmeas h₀

private theorem karlinMcGregor_nonneg_of_interior {n : ℕ} {s : ℂ} {p : TransitionDensity}
    {P : MarkovSemigroup (Chamber n)} (hP : HasHPInteriorDensity s p P)
    {t : Time} (ht : 0 < t) (x y : Chamber n) :
    0 ≤ karlinMcGregor p t x y := by
  by_cases hx : Strict x
  · by_cases hy : Strict y
    · have hh := (hP t ht x hx).1 y
      unfold hpDensity at hh
      exact nonneg_of_mul_nonneg_right hh
        (mul_pos (Real.exp_pos _) (div_pos (vandermonde_pos_of_strictMono hy)
          (vandermonde_pos_of_strictMono hx)))
    · rw [karlinMcGregor_eq_zero_of_not_strict_target _ _ hy]
  · rw [karlinMcGregor_eq_zero_of_not_strict_source _ _ hx]

private theorem karlinMcGregor_dual_nonneg {n : ℕ} {s : ℂ} {p q : TransitionDensity}
    {P : MarkovSemigroup (Chamber n)} (hP : HasHPInteriorDensity s p P)
    (hD : ScalarDoobDensity s n p q) {t : Time} (ht : 0 < t) (x y : Chamber n) :
    0 ≤ karlinMcGregor q t x y := by
  have hh := karlinMcGregor_nonneg_of_interior hP ht x y
  rw [karlinMcGregor_of_scalarDoob hD ht] at hh
  exact nonneg_of_mul_nonneg_right hh
    (mul_pos (Real.exp_pos _) (div_pos (dualParticleWeight_pos s y) (dualParticleWeight_pos s x)))

/-- Scalar analytic facts required for Theorem 5.1 beyond the scalar diffusion, its
density, and the generator computation. The same dual density occurs in all fields. -/
structure ScalarIntertwiningAnalyticInput (s : ℂ) (n : ℕ)
    (upper primal dual : TransitionDensity) : Prop where
  doob : ScalarDoobDensity s n primal dual
  startDifferentiable : ∀ t : Time, 0 < t → ∀ a b : ℝ,
    DifferentiableAt ℝ (fun v => upper t v b) a
  startDerivativeContinuous : ∀ t : Time, 0 < t →
    Continuous (Function.uncurry (negativeStartDerivative (upper t)))
  derivativeEnvelope : ∀ t : Time, 0 < t → ∀ a b : ℝ, ∃ G : ℝ → ℝ,
    Integrable G volume ∧ (∀ u, 0 ≤ G u) ∧
      ∀ v ∈ Icc a b, ∀ u, ‖negativeStartDerivative (upper t) v u‖ ≤ G u
  cdfDuality : ∀ t : Time, 0 < t → ∀ a b, scalarCDF (upper t) a b = ∫ v in Ici a, dual t b v
  dualReversible : ∀ t : Time, 0 < t → ∀ a b,
    dual t b a * dualSpeed s (n + 1) b = dual t a b * dualSpeed s (n + 1) a

/-- The analytic scalar input produces the actual raw intertwining by the two
block integrations. The finite HP densities supply both KM sign conditions. -/
theorem weightedIntertwining_of_finite_and_scalar {n : ℕ} {s : ℂ}
    {upper primal dual : TransitionDensity}
    {P : MarkovSemigroup (Chamber n)} {P' : MarkovSemigroup (Chamber (n + 1))}
    {S' Q : MarkovSemigroup ℝ}
    (hP : HasHPInteriorDensity s primal P) (hP' : HasHPInteriorDensity s upper P')
    (hS : IsScalarDiffusion.{u} (drift s (n + 1)) S' upper)
    (hQ : IsScalarDiffusion.{u} (dualDrift s (n + 1)) Q dual)
    (hA : ScalarIntertwiningAnalyticInput s n upper primal dual) : WeightedIntertwining (n := n) s upper dual := by
  let F : Time → ℝ → ℝ → ℝ := fun t => scalarCDF (upper t)
  have hqi (t : Time) (ht : 0 < t) (a : ℝ) : Integrable (dual t a) volume :=
    (transitionDensity_integrable_mass hQ ht a).1
  have hqc (t : Time) (ht : 0 < t) (b : ℝ) : Continuous (dual t b) :=
    (hQ.2.1 t ht).comp (continuous_const.prodMk continuous_id)
  have hrc (t : Time) (ht : 0 < t) :
      Continuous (Function.uncurry (negativeStartDerivative (F t))) := by
    have he : negativeStartDerivative (F t) = fun a b => dual t b a :=
      funext fun a => funext fun b =>
        negativeStartDerivative_cdf_of_duality (F t) (dual t) (hA.cdfDuality t ht)
          (fun a b => hasDerivAt_tail_integral (hqi t ht b) (hqc t ht b) a) a b
    rw [he]
    exact (hQ.2.1 t ht).comp continuous_swap
  apply weightedIntertwining_of_scalar_envelopes s upper dual F
  · intro t ht
    apply endpointInput_of_scalar_derivative
      (fun a => (transitionDensity_integrable_mass hS ht a).1)
      (fun a => (transitionDensity_integrable_mass hS ht a).2)
      (hA.startDerivativeContinuous t ht)
      (fun a b => (hA.derivativeEnvelope t ht a b).imp fun _ h => ⟨h.1, h.2.2⟩)
      (fun a b => ?_) (hrc t ht)
    simpa only [negativeStartDerivative, neg_neg] using (hA.startDifferentiable t ht a b).hasDerivAt
  · intro t ht
    exact ⟨hS.2.1 t ht, hA.startDerivativeContinuous t ht, hrc t ht,
      (fun a => (transitionDensity_integrable_mass hS ht a).1), hA.derivativeEnvelope t ht⟩
  · exact hA.cdfDuality
  · exact hqi
  · exact hqc
  · exact hA.dualReversible
  · intro t ht x _ y hy
    exact karlinMcGregor_nonneg_of_interior hP' ht x ⟨y, hy⟩
  · intro t ht z _ y hy
    exact karlinMcGregor_dual_nonneg hP hA.doob ht ⟨y, hy⟩ z

/-- Input producing the scalar dual and its analytic identities with the two
primal densities used by the finite levels. -/
def ScalarAnalyticInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (U V : MarkovSemigroup ℝ) (upper primal : TransitionDensity),
      IsScalarDiffusion.{u} (drift s (n + 1)) U upper →
      IsScalarDiffusion.{u} (drift s n) V primal →
      ∃ (Q : MarkovSemigroup ℝ) (dual : TransitionDensity),
        IsScalarDiffusion.{u} (dualDrift s (n + 1)) Q dual ∧
        ScalarIntertwiningAnalyticInput s n upper primal dual

theorem theorem51_of_scalarAnalyticInput
    (hScalar : ScalarAnalyticInput.{u}) (hFeller : Lemma43.{u})
    (hLink : ∀ n : ℕ, 0 < n → ∀ K : Kernel (Chamber (n + 1)) (Chamber n),
      IsSpectralLink K → MapsC0 K) : Theorem51.{u} := by
  intro s n hn P P' K hP hP' hK
  have hf := hFeller s n hn P hP
  have hf' := hFeller s (n + 1) (Nat.succ_pos n) P' hP'
  obtain ⟨p, T, hp, hden, _⟩ := hP
  obtain ⟨p', T', hp', hden', _⟩ := hP'
  obtain ⟨Q, q, hQ, hA⟩ := hScalar s n hn T' T p' p hp' hp
  have hRaw := weightedIntertwining_of_finite_and_scalar hden hden' hp' hQ hA
  let _ := hK.1
  apply intertwining_c0_of_strict hf hf' (hLink n hn K hK)
  intro t ht x hx
  exact intertwining_kernel_of_weighted hden hden' hK hp.2.1 hp'.2.1 hRaw hA.doob ht x hx



theorem theorem51_of_scalarAnalyticInput_and_feller
    (hScalar : ScalarAnalyticInput.{u}) (hFeller : Lemma43.{u}) : Theorem51.{u} :=
  theorem51_of_scalarAnalyticInput hScalar hFeller SpectralLink.mapsC0_of_isSpectralLink

end HuaPickrell
