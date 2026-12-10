module

public import InterlacingDiffusions.Analysis.ScalarDiffusionClock
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWallCorollaries
public import LaguerreEvolution.Internal.ScalarItoFormula
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Actual forward C² transport of arbitrary canonical unreflected prefix
equations. No bounded continuation or all-time original SDE is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The exact clipped-family specification uniquely determines the actual
canonical continuous local Brownian integral on one event for all times. -/
theorem scalar_canonicalLocalItoSpec_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K J : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hJ : CanonicalLocalItoSpec (hB := hB) (hBa := hBa) (hind := hind) K J) :
    ∀ᵐ ω ∂P, ∀ t, J t ω = continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  obtain ⟨_, _, I, hI, hJI⟩ := hJ
  obtain ⟨_, _, G, hG, hcanG⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  exact continuous_local_ito_unique hB.toIsPreBrownianReal ℱ hBa hind K hKc J _ I G
    (fun n => (hI n).2.2.1) (fun n => (hG n).2.2.1)
    (fun n => (hI n).2.2.2.2) (fun n => (hG n).2.2.2.2) hJI hcanG

/-- Genuine C² transport of a canonical equation on its supplied cutoff.
The auxiliary global semimartingale is constructed in the proof and proved
equal to the source path only through that cutoff. -/
theorem scalar_unreflected_prefix_C2_transform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {σ b : ℝ → ℝ} {cutoff : Ω → ℝ≥0}
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (σ' b' : ℝ → ℝ)
    (hnoise : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω →
      deriv g (S.path t ω) * σ (S.path t ω) = σ' (g (S.path t ω)))
    (hdrift : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω →
      deriv g (S.path t ω) * b (S.path t ω) +
        (1 / 2 : ℝ) * (iteratedDeriv 2 g (S.path t ω) * σ (S.path t ω)^2) =
          b' (g (S.path t ω))) :
    ∃ Q : UnreflectedPrefixEquation P B hB ℱ hBa hind σ' b' cutoff,
      Q.path = fun t ω => g (S.path t ω) := by
  let M := continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  obtain ⟨hMa, hMc, _⟩ := continuousLocalIto_spec hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  have hM0 := continuousLocalIto_zero_time hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  let Y := fun t ω => S.path 0 ω + adaptedTimePrimitive S.drift t ω + M t ω
  have hYa : StronglyAdapted ℱ Y := fun t =>
    (((S.adapted 0).mono (ℱ.mono bot_le)).add
      (adaptedTimePrimitive_stronglyAdapted ℱ S.drift S.drift_adapted t)).add (hMa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).2, hMc] with ω ha hm
    exact (continuous_const.add ha).add hm
  have hY0 : Y 0 =ᵐ[P] S.path 0 := by
    filter_upwards [hM0] with ω hm
    change M 0 ω = 0 at hm
    simp only [Y, adaptedTimePrimitive_zero, Pi.zero_apply, hm, add_zero]
  have hYS : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → Y t ω = S.path t ω := by
    filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).1,
      S.integral_equation] with ω ha he t ht
    dsimp only [Y]
    rw [ha t]
    have h := he t ht
    change S.path t ω - S.path 0 ω - _ = M t ω at h
    linarith only [h]
  have hYI (t : ℝ≥0) : (fun ω => Y t ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) =ᵐ[P]
      continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous t := by
    filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).1, hY0] with ω ha h0
    rw [h0]
    dsimp only [Y]
    rw [ha t]
    ring
  obtain ⟨J, hJa, hJc, hJspec, hF⟩ := scalar_ito_C2_continuous hB ℱ hBa hind
    Y S.drift S.noise hYa hYc S.drift_integrable S.noise_adapted S.noise_continuous hYI g hg
  let K := fun t ω => deriv g (Y t ω) * S.noise t ω
  let A := fun t ω => deriv g (Y t ω) * S.drift t ω +
    (1 / 2 : ℝ) * (iteratedDeriv 2 g (Y t ω) * S.noise t ω^2)
  have hdg : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.continuous_iteratedDeriv 1 (by norm_num)
  have hddg : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv' 2
  have hKa : StronglyAdapted ℱ K := fun t =>
    (hdg.comp_stronglyMeasurable (hYa t)).mul (S.noise_adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hYc, S.noise_continuous] with ω hy hn
    exact (hdg.comp hy).mul hn
  have hAa : StronglyAdapted ℱ A := fun t =>
    ((hdg.comp_stronglyMeasurable (hYa t)).mul (S.drift_adapted t)).add
      (stronglyMeasurable_const.mul ((hddg.comp_stronglyMeasurable (hYa t)).mul
        ((S.noise_adapted t).pow 2)))
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hYc, S.noise_continuous, S.drift_continuous] with ω hy hn hd
    exact ((hdg.comp hy).mul hd).add (continuous_const.mul ((hddg.comp hy).mul (hn.pow 2)))
  have hJcan := scalar_canonicalLocalItoSpec_eq hB ℱ hBa hind K J hKa hKc ⟨hJa, hJc, hJspec⟩
  refine ⟨{
    path := fun t ω => g (S.path t ω)
    noise := K
    drift := A
    adapted := fun t => hg.continuous.comp_stronglyMeasurable (S.adapted t)
    continuous_path := S.continuous_path.mono fun _ hs => hg.continuous.comp hs
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := hAa
    drift_continuous := hAc
    drift_integrable := hAc.mono fun _ ha s t => (ha.comp continuous_real_toNNReal).intervalIntegrable s t
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }, rfl⟩
  · filter_upwards [hYS, S.noise_prefix, hnoise] with ω he hn hj t ht
    change deriv g (Y t ω) * S.noise t ω = σ' (g (S.path t ω))
    rw [he t ht, hn t ht]
    exact hj t ht
  · filter_upwards [hYS, S.noise_prefix, S.drift_prefix, hdrift] with ω he hn hd hj t ht
    change deriv g (Y t ω) * S.drift t ω +
      (1 / 2 : ℝ) * (iteratedDeriv 2 g (Y t ω) * S.noise t ω^2) = b' (g (S.path t ω))
    rw [he t ht, hn t ht, hd t ht]
    exact hj t ht
  · filter_upwards [hF, hYS, hY0, hJcan, hYc, S.drift_continuous, S.noise_continuous]
      with ω hf he h0 hj hy hd hn t ht
    have h := hf t
    have hdi : IntegrableOn (fun r : ℝ => deriv g (Y r.toNNReal ω) * S.drift r.toNNReal ω)
        (Ioc (0 : ℝ) (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
        ((((hdg.comp hy).mul hd).comp continuous_real_toNNReal).intervalIntegrable 0 t)
    have hqi : IntegrableOn (fun r : ℝ => (1 / 2 : ℝ) *
        (iteratedDeriv 2 g (Y r.toNNReal ω) * S.noise r.toNNReal ω^2))
        (Ioc (0 : ℝ) (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
        (((continuous_const.mul ((hddg.comp hy).mul (hn.pow 2))).comp
          continuous_real_toNNReal).intervalIntegrable 0 t)
    have hAI : (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) =
        (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv g (Y r.toNNReal ω) * S.drift r.toNNReal ω) +
          (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
            iteratedDeriv 2 g (Y r.toNNReal ω) * S.noise r.toNNReal ω^2 := by
      change (∫ r in Ioc (0 : ℝ) (t : ℝ),
        deriv g (Y r.toNNReal ω) * S.drift r.toNNReal ω +
          (1 / 2 : ℝ) * (iteratedDeriv 2 g (Y r.toNNReal ω) * S.noise r.toNNReal ω^2)) = _
      rw [integral_add hdi hqi, integral_const_mul]
    rw [he t ht, h0, hj t] at h
    change g (S.path t ω) - g (S.path 0 ω) - (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) = _
    rw [hAI]
    linarith only [h]

end InterlacingDiffusions.Stochastic
