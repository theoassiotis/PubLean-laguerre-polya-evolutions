import GLNSpde.Entire.GLFiniteEmbeddedResidual
import GLNSpde.Entire.PositiveGLISDENonintersection
import GLNSpde.Finite.ClosedGLStrictSupport
import ISDE.Characteristic.FiniteResidualConvergence
import ISDE.Characteristic.ProjectedPathSupport

/-! Deterministic compact-prefix convergence for GL residuals and their
clocks on embedded finite paths. The correction removes the finite
Rider–Valkó immigration. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde

open ISDE
open LaguerreGeneral.Internal

private theorem tendstoUniformlyOn_glFiniteResidualCorrection (T : Time) :
    TendstoUniformlyOn (fun n : ℕ => fun t : Time => (t : ℝ) / (2 * ((n : ℝ) + 1)))
      (fun _ => 0) atTop (Icc 0 T) := by
  have hConst : Tendsto (fun n : ℕ => (T : ℝ) / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((T : ℝ) / 2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hConst ε hε] with n hn t ht
  rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
  apply lt_of_le_of_lt _ hn
  rw [div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ht.2) (by positivity)

/-- On a compact prefix the GL finite residuals converge uniformly to the
enhanced ISDE residual with the drift parameter `-θ`. -/
theorem tendstoUniformlyOn_glFiniteEmbeddedResidual (θ : ℝ) (i : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (T : Time) (hs : ∀ t, IsStrict (particles (p t)))
    (hN : ∀ n, embedPath (takeFinitePath (n+1) (pN n)) = pN n ∧
      ∀ t, (takeFinitePath (n+1) (pN n) t).val ∈ Finite.strictPositiveFiniteChamber (n+1)) :
    TendstoUniformlyOn (fun n t => glFiniteEmbeddedResidual θ n i t (pN n))
      (fun t => enhancedParticleResidual (-θ) i t p) atTop (Icc 0 T) := by
  have h := (tendstoUniformlyOn_finiteEmbeddedResidual (-θ) i p pN hp T hs hN).add
    (tendstoUniformlyOn_glFiniteResidualCorrection T)
  change TendstoUniformlyOn (fun n t => glFiniteEmbeddedResidual θ n i t (pN n))
    (fun t => enhancedParticleResidual (-θ) i t p + 0) atTop (Icc 0 T) at h
  simpa only [add_zero] using h

/-- Convergence of capped GL trace-residual clocks at the same good levels
as in the ISDE stopping argument. -/
theorem tendsto_glFiniteResidualTraceClock (θ : ℝ) (K : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (hs : ∀ t, IsStrict (particles (p t)))
    (hN : ∀ n, embedPath (takeFinitePath (n+1) (pN n)) = pN n ∧
      ∀ t, (takeFinitePath (n+1) (pN n) t).val ∈ Finite.strictPositiveFiniteChamber (n+1))
    (S : Path ℝ) (hS : ∀ t, S t = residualTraceSize K (enhancedParticleResidual (-θ)) t p)
    (T : Time) (R : ℝ) (hGood : ContinuousAt (cappedUpwardHitTime T R) S) :
    Tendsto (fun n => boundedClosedExitTime (residualTraceSensor K (glFiniteEmbeddedResidual θ n) R)
        T (pN n)) atTop
      (𝓝 (boundedClosedExitTime (residualTraceSensor K (enhancedParticleResidual (-θ)) R) T p)) := by
  let Sn (n : ℕ) : Path ℝ :=
    ⟨fun t => residualTraceSize K (glFiniteEmbeddedResidual θ n) t (pN n),
      continuous_residualTraceSize K _ _ (fun i _ =>
        continuous_glFiniteEmbeddedResidual_of_strict θ n i _ (fun t => ((hN n).2 t).1))⟩
  have hSc : Tendsto Sn atTop (𝓝 S) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro U hU
    obtain ⟨L,hL⟩ := hU.bddAbove
    have hsub : U ⊆ Icc 0 L := fun t ht => ⟨bot_le, hL ht⟩
    apply (tendstoUniformlyOn_residualTraceSize K (glFiniteEmbeddedResidual θ) _ hp hU (fun i _ =>
      (tendstoUniformlyOn_glFiniteEmbeddedResidual θ i p pN hp L hs hN).mono hsub)).congr_right
    intro t _
    exact (hS t).symm
  have hc := hGood.tendsto.comp hSc
  have hRaw (n : ℕ) : boundedClosedExitTime
      (residualTraceSensor K (glFiniteEmbeddedResidual θ n) R) T (pN n) = cappedUpwardHitTime T R (Sn n) :=
    rawResidualClock_eq_cappedUpwardHitTime K _ _ _ (fun _ => rfl) T R
  rw [rawResidualClock_eq_cappedUpwardHitTime K _ _ S hS T R]
  exact hc.congr fun n => (hRaw n).symm

/-- The mass-preserving initial approximation is strictly positive and
simple when the limiting row is strictly positive and simple. -/
theorem positiveApproximation_strict (v : Draft.UpsilonPlus) (hv : Draft.strictPositive v.val.1)
    (n : ℕ) : (positiveApproximation v n).val ∈ Finite.strictPositiveFiniteChamber (n+1) := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hex : 0 ≤ positiveApproximationExcess v n := by
    unfold positiveApproximationExcess
    rw [Fin.sum_univ_eq_sum_range v.val.1]
    exact sub_nonneg.mpr ((v.2.2.1.sum_le_tsum _ (fun i _ => v.2.1.2 i)).trans v.2.2.2)
  exact ⟨fun _ _ hij => add_lt_add_left (mul_lt_mul_of_pos_left (hv.1 hij) hn) _,
    fun i => add_pos_of_pos_of_nonneg (mul_pos hn (hv.2 i.val)) hex⟩

theorem ae_glFiniteEnhancedISDELaw_exactImage_strict (θ : ℝ) {n : ℕ} (x : StrictWPlus (n+1)) :
    ∀ᵐ p ∂(glFiniteEnhancedISDELaw θ x.val).toMeasure,
      embedPath (takeFinitePath (n+1) p) = p ∧
        ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1) := by
  rw [glFiniteEnhancedISDELaw, ProbabilityMeasure.toMeasure_map]
  have hM : MeasurableSet {p : Path OmegaPlus | embedPath (takeFinitePath (n+1) p) = p ∧
      ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1)} :=
    (isClosed_eq (continuous_embedPath.comp (continuous_takeFinitePath _)) continuous_id).measurableSet.inter
      ((continuous_takeFinitePath _).measurable (measurableSet_strictFinitePath _))
  apply (ae_map_iff measurable_embedUnscaledPath.aemeasurable hM).mpr
  filter_upwards [closedGLFiniteLaw_strict_positive_everywhere θ x] with p hp
  change embedPath (takeFinitePath (n+1) (embedUnscaledPath p)) = embedUnscaledPath p ∧
    ∀ t, (takeFinitePath (n+1) (embedUnscaledPath p) t).val ∈ Finite.strictPositiveFiniteChamber (n+1)
  rw [takeFinitePath_embedUnscaledPath]
  refine ⟨rfl, fun t => ?_⟩
  change StrictAnti (fun i => (p t).val i / ((n + 1 : ℕ) : ℝ)) ∧
    ∀ i, 0 < (p t).val i / ((n + 1 : ℕ) : ℝ)
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  exact ⟨fun _ _ hij => div_lt_div_of_pos_right ((hp t).1 hij) hn,
    fun i => div_pos ((hp t).2 i) hn⟩

theorem ae_glFiniteEnhancedISDELaw_approx_initial_trace (θ : ℝ) (v : Draft.UpsilonPlus) (n : ℕ) :
    ∀ᵐ p ∂(glFiniteEnhancedISDELaw θ (positiveApproximation v n)).toMeasure,
      gamma (p 0) = gamma (positiveISDEOmega v) := by
  rw [glFiniteEnhancedISDELaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_embedUnscaledPath.aemeasurable
    (isClosed_eq (continuous_gamma.comp (continuous_eval_const (0 : Time))) continuous_const).measurableSet).mpr
  filter_upwards [closedGLFiniteLaw_start θ (positiveApproximation v n)] with p hp
  apply Subtype.ext
  change (gamma (embedUnscaled (p 0)) : ℝ) = v.val.2
  rw [hp, gamma_embedUnscaled]
  simpa only [Draft.scaledRow, Finset.sum_div] using sum_scaled_positiveApproximation v n

theorem tendsto_glFiniteEnhancedISDELaw (θ : ℝ) (v : Draft.UpsilonPlus)
    (a : (n : ℕ) → Draft.WPlus (n+1))
    (ha : Tendsto (fun n => Draft.positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => glFiniteEnhancedISDELaw θ (a n)) atTop
      (𝓝 (positiveISDEPathLaw (glBoundaryPathFamily θ v))) := by
  obtain ⟨ν, hν, hlim⟩ := (glBoundaryPathFamily_spec θ).2 v a ha
  have hν' : ν = fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n)) :=
    funext fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hν n)
  rw [hν'] at hlim
  simp_rw [glFiniteEnhancedISDELaw_eq]
  exact (positiveISDEPathLawHomeomorph.continuous.tendsto _).comp hlim

theorem ae_glBoundaryISDELaw_strict (θ : ℝ) (v : Draft.UpsilonPlus)
    (hv : Draft.strictPositive v.val.1) :
    ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      ∀ t, IsStrict (particles (p t)) := by
  rw [positiveISDEPathLaw, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff positiveISDEPathHomeomorph.measurable.aemeasurable
    measurableSet_strictEnhancedPaths).mpr (proposition25_strict θ v hv)

theorem ae_glBoundaryISDELaw_initial (θ : ℝ) (v : Draft.UpsilonPlus) :
    ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure, p 0 = positiveISDEOmega v := by
  rw [positiveISDEPathLaw, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff positiveISDEPathHomeomorph.measurable.aemeasurable
    (isClosed_eq (continuous_eval_const (0 : Time)) continuous_const).measurableSet).mpr
    (((glBoundaryPathFamily_spec θ).1.1 v).mono fun _ hp => congrArg positiveISDEOmega hp)

end GLNSpde
