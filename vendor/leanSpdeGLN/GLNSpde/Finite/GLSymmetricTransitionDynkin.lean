module

public import GLNSpde.Finite.ClosedLogContinuity
public import GLNSpde.Finite.GLSymmetricDynkinLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! The deterministic-time Dynkin identity for finite positive initial
rows, with the exact continuous symmetric generator. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

variable {n : ℕ}

set_option maxHeartbeats 700000 in
/-- Integrating the symmetric Dynkin martingale gives the transition
expectation identity under any path law starting at the fixed row. -/
theorem finitePathLaw_glSymmetricDynkin_of_martingale (θ : ℝ) (x : WPlus n)
    (μ : PathLaw (WPlus n)) (hstart : startsAt μ x)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y)
    (hM : Martingale (fun t p => glSymmetricResidual θ f hf p t) pathFiltration
      (μ : Measure (Path (WPlus n)))) (T : Time) :
    (∫ p : Path (WPlus n), f (p T).val ∂(μ : Measure _)) =
      f x.val + timeIntegral (fun r => ∫ p : Path (WPlus n), glSymmetricGenerator θ f (p r).val
        ∂(μ : Measure _)) T := by
  let μ := (μ : Measure (Path (WPlus n)))
  let ℓ (y : WPlus n) := glSymmetricGenerator θ f y.val
  have hℓ : Continuous ℓ := (continuous_glSymmetricGenerator θ f hf).comp continuous_subtype_val
  have hcg : HasCompactSupport (glSymmetricGenerator θ f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_glSymmetricGenerator_subset θ f hf hs)
  obtain ⟨Cf, hCf⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨Cg, hCg⟩ := hcg.exists_bound_of_continuous (continuous_glSymmetricGenerator θ f hf)
  have hmean : (∫ p, glSymmetricResidual θ f hf p T ∂μ) = 0 := by
    have he := hM.setIntegral_eq (show (0 : Time) ≤ T by positivity) MeasurableSet.univ
    simpa only [setIntegral_univ, glSymmetricResidual_zero, integral_zero] using he.symm
  have hft (s : Time) : Integrable (fun p : Path (WPlus n) => f (p s).val) μ := by
    apply (integrable_const Cf).mono'
      ((hf.continuous.measurable.comp measurable_subtype_coe).comp
        (ContinuousMap.measurable_eval s)).aestronglyMeasurable
    exact ae_of_all _ fun p => hCf (p s).val
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have htwo : Integrable (fun q : Path (WPlus n) × ℝ => ℓ (q.1 q.2.toNNReal)) (μ.prod ν) := by
    have hj : Continuous (fun q : Path (WPlus n) × ℝ => ℓ (q.1 q.2.toNNReal)) :=
      hℓ.comp (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    exact (integrable_const Cg).mono' hj.measurable.aestronglyMeasurable
      (ae_of_all _ fun q => hCg (q.1 q.2.toNNReal).val)
  have htime : Integrable (fun p : Path (WPlus n) => timeIntegral (fun r => ℓ (p r)) T) μ := by
    simpa only [timeIntegral, ν, intervalIntegral.integral_of_le T.coe_nonneg] using htwo.integral_prod_left
  have hswap : (∫ p : Path (WPlus n), timeIntegral (fun r => ℓ (p r)) T ∂μ) =
      timeIntegral (fun r => ∫ p : Path (WPlus n), ℓ (p r) ∂μ) T := by
    simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
    exact integral_integral_swap (μ := μ) (ν := ν)
      (f := fun (p : Path (WPlus n)) (r : ℝ) => ℓ (p r.toNNReal)) htwo
  have hinit : (∫ p : Path (WPlus n), f (p 0).val ∂μ) = f x.val := by
    change ∀ᵐ p ∂μ, p 0 = x at hstart
    rw [integral_congr_ae (hstart.mono fun p hp => congrArg (fun y : WPlus n => f y.val) hp)]
    simp
  change (∫ p : Path (WPlus n), (f (p T).val - f (p 0).val) -
    timeIntegral (fun r => ℓ (p r)) T ∂μ) = 0 at hmean
  have hsub : Integrable (fun p : Path (WPlus n) => f (p T).val - f (p 0).val) μ :=
    (hft T).sub (hft 0)
  rw [integral_sub hsub htime, integral_sub (hft T) (hft 0), hinit, hswap] at hmean
  change (∫ p : Path (WPlus n), f (p T).val ∂μ) =
    f x.val + timeIntegral (fun r => ∫ p : Path (WPlus n), ℓ (p r) ∂μ) T
  linarith only [hmean]

/-- The transition expectation at a positive start, including a tied one,
equals the starting test value plus the integrated generator expectations. -/
theorem positiveFiniteEntryPathLaw_dynkin (θ : ℝ) (x : PositiveFiniteRow n)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) (T : Time) :
    (∫ p : Path (WPlus n), f (p T).val ∂(positiveFiniteEntryPathLaw θ x : Measure _)) =
      f x.val.val + timeIntegral (fun r => ∫ p : Path (WPlus n), glSymmetricGenerator θ f (p r).val
        ∂(positiveFiniteEntryPathLaw θ x : Measure _)) T :=
  finitePathLaw_glSymmetricDynkin_of_martingale θ x.val (positiveFiniteEntryPathLaw θ x)
    (positiveFiniteEntryPathLaw_start θ x) f hf hc hs
    (closedPositivePathProbability_glSymmetricResidual_martingale θ (positiveFiniteRowLog x).val
      (positiveFiniteRowLog x).property f hf hc hs) T

/-- The right derivative at time zero is the continuous symmetric
generator at the initial row, including positive ties. This is a
pointwise statement about the transition expectation. -/
theorem positiveFiniteEntryPathLaw_hasDerivWithinAt_zero (θ : ℝ) (x : PositiveFiniteRow n)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ p : Path (WPlus n), f (p t.toNNReal).val ∂(positiveFiniteEntryPathLaw θ x : Measure _))
      (glSymmetricGenerator θ f x.val.val) (Ici 0) 0 := by
  let μ := (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n)))
  let ℓ (y : WPlus n) := glSymmetricGenerator θ f y.val
  let g (t : ℝ) := ∫ p : Path (WPlus n), ℓ (p t.toNNReal) ∂μ
  have hℓ : Continuous ℓ := (continuous_glSymmetricGenerator θ f hf).comp continuous_subtype_val
  have hcg : HasCompactSupport (glSymmetricGenerator θ f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_glSymmetricGenerator_subset θ f hf hs)
  obtain ⟨Cg, hCg⟩ := hcg.exists_bound_of_continuous (continuous_glSymmetricGenerator θ f hf)
  have hg : Continuous g := by
    rw [continuous_iff_seqContinuous]
    intro t u htu
    apply tendsto_integral_of_dominated_convergence (fun _ => Cg)
    · exact fun k => (hℓ.measurable.comp (ContinuousMap.measurable_eval (t k).toNNReal)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ fun p => hCg (p (t k).toNNReal).val
    · exact ae_of_all _ fun p => ((hℓ.comp (p.continuous.comp continuous_real_toNNReal)).continuousAt.tendsto).comp htu
  have hg₀ : g 0 = glSymmetricGenerator θ f x.val.val := by
    have he := positiveFiniteEntryPathLaw_start θ x
    change ∀ᵐ p ∂μ, p 0 = x.val at he
    change (∫ p, ℓ (p (0 : ℝ).toNNReal) ∂μ) = _
    simp only [Real.toNNReal_zero]
    rw [integral_congr_ae (he.mono fun p hp => congrArg ℓ hp)]
    simp [ℓ]
  have hprim := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [hg₀] at hprim
  have hD : HasDerivWithinAt (fun t : ℝ => f x.val.val + ∫ r in (0 : ℝ)..t, g r)
      (glSymmetricGenerator θ f x.val.val) (Ici 0) 0 :=
    (hprim.const_add (f x.val.val)).hasDerivWithinAt
  apply hD.congr_of_mem _ (by simp)
  intro t ht
  have h := positiveFiniteEntryPathLaw_dynkin θ x f hf hc hs t.toNNReal
  simpa only [timeIntegral, Real.coe_toNNReal _ ht, g, ℓ, μ] using h

end GLNSpde
