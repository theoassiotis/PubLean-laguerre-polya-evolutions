module

public import LaguerrePolyaEvolutions.SignedDualMixedLogCutoff
public import LaguerrePolyaEvolutions.SignedDualMixedLogPhase
public import LaguerrePolyaEvolutions.SignedDualMixedSpectralIto
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The stopped phase martingales converge to the full finite-horizon
characteristic identities under the Vandermonde-tilted law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory GLNSpde GLNSpde.Draft LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology BigOperators

namespace LaguerrePolyaEvolutions

/-- Drift of the log coordinates on the reference clock after the Doob transform. -/
def logWeightDoobDrift {n : ℕ} (θ : ℝ) (v : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ)
    (i : Fin n) : ℝ := glLogDrift θ n + vectorPartial v i z / v z

theorem measurable_logWeightDoobDrift {n : ℕ} (θ : ℝ) {v : (Fin n → ℝ) → ℝ}
    (hv : ContDiff ℝ 2 v) : Measurable (logWeightDoobDrift θ v) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.add ((vectorPartial_continuous _ hv i).measurable.div hv.continuous.measurable)

nonrec theorem Continuous.logWeightDoobDrift {n : ℕ} (θ : ℝ) {v : (Fin n → ℝ) → ℝ}
    (hv : ContDiff ℝ 2 v) {X : Time → Fin n → ℝ} (hX : Continuous X)
    (hpos : ∀ t, 0 < v (X t)) : Continuous (fun t => logWeightDoobDrift θ v (X t)) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (((vectorPartial_continuous _ hv i).comp hX).div
    (hv.continuous.comp hX) fun t => (hpos t).ne')

/-- The full phase test on the original Gaussian reference realization. -/
def referenceLogSpectralTest {n : ℕ} (θ : ℝ) (x ξ : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (g : ℝ → ℝ) (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  let X := constructedIndependentLogBrownian θ x
  Real.exp (glLogProjectionVariance ξ * (t : ℝ) / 2) * g
    (∑ i, ξ i * (X t ω i - X 0 ω i -
      adaptedTimePrimitive (fun r η => logWeightDoobDrift θ v (X r η) i) t ω))

/-- Removing the compact stop retains both deterministic-time event
integrals under the same real-horizon probability measure. -/
theorem referenceLogSpectralTest_setIntegral_eq {n : ℕ} (θ : ℝ) (x ξ : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v)
    (hve : ∀ z, glLogBaseGenerator θ v z = glVandermondeRate θ n * v z)
    (hx : 0 < v x) (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1)
    {s T : Time} (hsT : s ≤ T) {D : Process (ConstructedLogBrownianSpace n) ℝ}
    (hD : Martingale D (constructedLogBrownianFiltration n) (constructedLogBrownianMeasure n))
    (hDc : ∀ ω, Continuous (fun t => D t ω))
    (Q : Measure (ConstructedLogBrownianSpace n)) [IsProbabilityMeasure Q]
    (hQ : Q = (constructedLogBrownianMeasure n).withDensity (fun ω => ENNReal.ofReal (D T ω)))
    (hDnonneg : ∀ᵐ ω ∂constructedLogBrownianMeasure n, 0 ≤ D T ω)
    (hDmatch : ∀ ω t, (∀ r ≤ t, 0 < v (constructedIndependentLogBrownian θ x r ω)) →
      D t ω = Real.exp (-glVandermondeRate θ n * (t : ℝ)) *
        v (constructedIndependentLogBrownian θ x t ω) / v x)
    (hsurvive : ∀ᵐ ω ∂Q, ∀ r ≤ T, 0 < v (constructedIndependentLogBrownian θ x r ω))
    {A : Set (ConstructedLogBrownianSpace n)} (hA : MeasurableSet[constructedLogBrownianFiltration n s] A) :
    (∫ ω in A, referenceLogSpectralTest θ x ξ v g s ω ∂Q) =
    ∫ ω in A, referenceLogSpectralTest θ x ξ v g T ω ∂Q := by
  let τ := mixedLogStrictCutoff θ x v T
  let corr := mixedLogCutoffCorrection v
  let M (k : ℕ) := stoppedProcess (glLogPhaseSpectralTest θ x ξ (corr k) g)
    (fun ω => (τ k ω : WithTop Time))
  let C := Real.exp (glLogProjectionVariance ξ * (T : ℝ) / 2)
  have hM (k : ℕ) : Martingale (M k) (constructedLogBrownianFiltration n) Q := by
    refine glLogPhaseSpectralTest_stopped_martingale_of_density θ x ξ v hv hve
      (continuous_mixedLogCutoffCorrection hv k) g dg hgc hg hdg hgb hdgb T (τ k)
      (mixedLogStrictCutoff_isStoppingTime θ x v hv.continuous T k)
      (mixedLogStrictCutoff_le θ x v T k) (K := Metric.closedBall 0 ((k : ℝ) + 1))
      (isCompact_closedBall _ _) ?_ ?_ hD hDc Q hQ hDnonneg ?_
    · intro ω hp t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (mixedLogStrictCutoff_bounds θ x v hv.continuous T k ω hp ht).1
    · intro ω hp t ht i
      exact (mixedLogCutoffCorrection_mul v k _ i
        (mixedLogStrictCutoff_bounds θ x v hv.continuous T k ω hp ht).2).symm
    · exact ae_of_all _ fun ω t ht => hDmatch ω t
        (mixedLogStrictCutoff_survival θ x v hv.continuous hx T k ω ht)
  have hlim (t : Time) (ht : t ≤ T) :
      Tendsto (fun k => ∫ ω in A, M k t ω ∂Q) atTop
        (𝓝 (∫ ω in A, referenceLogSpectralTest θ x ξ v g t ω ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun k => (hM k |>.integrable t).integrableOn.aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ (glLogPhaseSpectralTest_stopped_bound θ x ξ (corr k) g hgb
        T (τ k) (mixedLogStrictCutoff_le θ x v T k) t)
    · apply ae_restrict_of_ae
      filter_upwards [hsurvive] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [mixedLogStrictCutoff_eventually_horizon_and_bounds θ x v hv.continuous
        T ω hω] with k hk
      simp only [M, stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe, show τ k ω = T from hk.1, min_eq_left ht]
      unfold glLogPhaseSpectralTest referenceLogSpectralTest
      rw [glLogPhase_eq_projection_of_prefix θ x ξ (continuous_mixedLogCutoffCorrection hv k) t ω]
      intro r hr i
      unfold logWeightDoobDrift
      rw [mixedLogCutoffCorrection_eq _ _ _ _ (hk.2 r (hr.trans ht)).2.le]
  have heq : (fun k => ∫ ω in A, M k s ω ∂Q) = fun k => ∫ ω in A, M k T ω ∂Q :=
    funext fun k => (hM k).setIntegral_eq hsT hA
  have hs := hlim s hsT
  rw [heq] at hs
  exact tendsto_nhds_unique hs (hlim T le_rfl)

end LaguerrePolyaEvolutions
