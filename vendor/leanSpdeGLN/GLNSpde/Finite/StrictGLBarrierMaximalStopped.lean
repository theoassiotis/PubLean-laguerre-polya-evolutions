import GLNSpde.Finite.StrictGLBarrierMaximalInsertion
import ISDE.Finite.ContinuousClosedExitMartingale
import ISDE.Finite.StrictDoobCompactExit

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace GLNSpde
open Draft LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
variable {n : ℕ}

private theorem martingale_capped {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P) (T : Time) :
    Martingale (fun t => M (min t T)) ℱ P := by
  apply ISDE.Finite.martingale_of_setIntegral_eq ℱ _
    (fun t => (hM.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left _ _)))
    (fun t => hM.integrable (min t T))
  intro s t hst A hA
  by_cases hs : s ≤ T
  · rw [min_eq_left hs]
    exact (hM.setIntegral_eq (le_min hst hs) hA).symm
  · rw [min_eq_right (le_of_not_ge hs), min_eq_right ((le_of_not_ge hs).trans hst)]

private theorem glSymmetricResidual_capped_bound (θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ z (e : Equiv.Perm (Fin n)), f (fun k => z (e k)) = f z) (T : Time) :
    ∃ C : ℝ, ∀ t (p : Path (WPlus n)), ‖glSymmetricResidual θ f hf p (min t T)‖ ≤ C := by
  have hgc : HasCompactSupport (glSymmetricGenerator θ f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_glSymmetricGenerator_subset θ f hf hs)
  obtain ⟨Cf,hCf⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨Cg,hCg⟩ := hgc.exists_bound_of_continuous (continuous_glSymmetricGenerator θ f hf)
  refine ⟨Cf+Cf+Cg*(T:ℝ),fun t p => ?_⟩
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := ((min t T : Time):ℝ))
    (f := fun r => glSymmetricGenerator θ f (p r.toNNReal).val)
    (fun r _ => hCg _)
  rw [sub_zero,abs_of_nonneg (min t T).coe_nonneg] at hI
  change ‖f (p (min t T)).val - f (p 0).val - _‖ ≤ _
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hCf _) (hCf _)))
    (hI.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right t T) hCg0)))

/-- Nonnegative smooth strict-chamber tests with nonpositive exact GL
formal generator have decreasing expectation at every compact closed exit. -/
theorem strictGL_stopped_barrier_expectation (θ : ℝ) (x : StrictWPlus n)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, ContDiffAt ℝ ∞ F z)
    (hF0 : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, 0 ≤ F z)
    (hL : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, glFormalGenerator θ F z ≤ 0)
    (q : Time → Path (WPlus n) → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))),
      Continuous (fun t => q t p)) (T : Time)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ISDE.Finite.strictPositiveFiniteChamber n)
    (hStay : ∀ᵐ p ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))),
      ∀ t ≤ boundedClosedExitTime q T p, (p t).val ∈ K) :
    let Y (p : Path (WPlus n)) := F (p (boundedClosedExitTime q T p)).val
    Integrable Y (closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))) ∧
      (∀ᵐ p ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))), 0 ≤ Y p) ∧
      (∫ p, Y p ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus n)))) ≤ F x.val.val := by
  let P := (closedGLFiniteLaw θ x.val : Measure (Path (WPlus n)))
  let τ := boundedClosedExitTime q T
  obtain ⟨f,hf,hfK,hfs,hfNear⟩ := exists_strictGL_symmetricInsertion hK hKU F hF
  let hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  let A (t : Time) (p : Path (WPlus n)) := glSymmetricResidual θ f hf2 p (min t T)
  let M := ISDE.Finite.closedExitStopped q T A
  have hAc (p : Path (WPlus n)) : Continuous (fun t => A t p) :=
    (glSymmetricResidual θ f hf2 p).continuous.comp (continuous_id.min continuous_const)
  have hAm : Martingale A pathFiltration P := martingale_capped _ _
    (closedGLFiniteLaw_glSymmetricResidual_martingale θ x.val f hf2 hfK hfs) T
  obtain ⟨C,hC⟩ := glSymmetricResidual_capped_bound θ f hf2 hfK hfs T
  have hMm : Martingale M pathFiltration P := ISDE.Finite.martingale_closedExitStopped
    pathFiltration q hqa hqc T A hAm (ae_of_all _ hAc) C (ae_of_all _ fun p t => hC t p)
  have hMe := ISDE.Finite.ae_closedExitStopped_eq q T hqc A (ae_of_all _ hAc)
  have hM0 : M 0 =ᵐ[P] 0 := hMe.mono fun p hp => by simpa [A] using hp 0
  have hMeanM : (∫ p, M T p ∂P) = 0 := by
    have h := hMm.setIntegral_eq (bot_le : (0:Time) ≤ T) (s := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    change (∫ p, M 0 p ∂P) = _ at h
    rw [integral_congr_ae hM0] at h
    simpa only [Pi.zero_apply,integral_zero] using h.symm
  let Y (p : Path (WPlus n)) := f (p (τ p)).val
  have hτm : AEMeasurable τ P := ISDE.Finite.aemeasurable_boundedClosedExitTime pathFiltration q hqa hqc T
  have hYm : AEMeasurable Y P := (hf.continuous.measurable.comp measurable_subtype_coe).comp_aemeasurable
    (continuous_eval.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hτm))
  obtain ⟨D,hD⟩ := hfK.exists_bound_of_continuous hf.continuous
  have hYi : Integrable Y P := (integrable_const D).mono' hYm.aestronglyMeasurable
    (ae_of_all _ fun p => hD _)
  have hEq : Y =ᵐ[P] fun p => F (p (τ p)).val := hStay.mono fun p hp =>
    (hfNear _ (hp (τ p) le_rfl)).eq_of_nhds
  have hNonneg : ∀ᵐ p ∂P, 0 ≤ F (p (τ p)).val :=
    hStay.mono fun p hp => hF0 _ (hKU (hp (τ p) le_rfl))
  have hBound : Y ≤ᵐ[P] fun p => F x.val.val + M T p := by
    filter_upwards [hStay,closedGLFiniteLaw_start θ x.val,hMe] with p hp h0 hm
    have hτT := boundedClosedExitTime_le q T p
    have hI : timeIntegral (fun r => glSymmetricGenerator θ f (p r).val) (τ p) ≤ 0 := by
      unfold timeIntegral
      rw [intervalIntegral.integral_of_le (τ p).coe_nonneg]
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hz := hp r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      rw [glSymmetricGenerator_eq θ f hf2 hfs _ (fun i j hij he =>
        False.elim (hij ((hKU hz).1.injective he)))]
      change glFormalGenerator θ f (p r.toNNReal).val ≤ 0
      rw [glFormalGenerator_germ θ (hfNear _ hz)]
      exact hL _ (hKU hz)
    have he := hm T
    change M T p = glSymmetricResidual θ f hf2 p (min (min T (τ p)) T) at he
    rw [min_eq_right hτT,min_eq_left hτT] at he
    change M T p = Y p - f (p 0).val - timeIntegral (fun r => glSymmetricGenerator θ f (p r).val) (τ p) at he
    rw [(hfNear _ (hp 0 bot_le)).eq_of_nhds,h0] at he
    change M T p = Y p - F x.val.val - timeIntegral (fun r => glSymmetricGenerator θ f (p r).val) (τ p) at he
    linarith
  have hMean := integral_mono_ae hYi ((integrable_const _).add (hMm.integrable T)) hBound
  simp only [Pi.add_apply] at hMean
  rw [integral_add (integrable_const _) (hMm.integrable T),integral_const,
    probReal_univ,one_smul,hMeanM,add_zero] at hMean
  exact ⟨hYi.congr hEq,hNonneg,by rwa [← integral_congr_ae hEq]⟩

end GLNSpde
