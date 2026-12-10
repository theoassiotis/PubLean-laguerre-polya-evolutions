module

public import MatrixBougerol.ContinuousPredictableL2
public import LaguerreEvolution.Internal.BoundedProcessExpectation
public import LaguerreEvolution.Internal.IntegralGronwallBound

/-! Absorption at zero from a genuine bounded nonnegative SDE. The
expectation comparison is derived from its actual canonical integral equation;
no state L² or expected-drift inequality is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.BoundedNonnegativeSDEGronwall

/-- A bounded nonnegative actual SDE starting at zero stays zero. The drift
only needs continuous paths and its pathwise upper bound by cV: no separate
drift amplitude, expectation, adaptation or integrability premise is needed. -/
theorem bounded_nonnegative_sde_eq_zero {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (V a : ℝ≥0 → Ω → ℝ) (σ : α → ℝ≥0 → Ω → ℝ)
    (hVa : StronglyAdapted ℱ V) (hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) (D : ℝ≥0) (C : α → ℝ≥0)
    (hVb : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω ∧ V t ω ≤ (D : ℝ))
    (hσb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖σ j t ω‖ ≤ (C j : ℝ)) (hV0 : V 0 =ᵐ[P] 0)
    (hVI : ∀ᵐ ω ∂P, ∀ T, V T ω - V 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (σ j) (hσa j) (hσc j) T ω)
    (c : ℝ) (hc : 0 ≤ c) (haV : ∀ᵐ ω ∂P, ∀ t, a t ω ≤ c * V t ω) :
    ∀ᵐ ω ∂P, ∀ t, V t ω = 0 := by
  have hVm t : AEStronglyMeasurable (V t) P := ((hVa t).mono (ℱ.le t)).aestronglyMeasurable
  have hVnorm : ∀ᵐ ω ∂P, ∀ t, ‖V t ω‖ ≤ (D : ℝ) := by
    filter_upwards [hVb] with ω h t
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h t).1] using (h t).2
  have hVint t : Integrable (V t) P :=
    (integrable_const (D : ℝ)).mono' (hVm t) (hVnorm.mono fun _ h => h t)
  have hMeanCont := bounded_process_expectation_continuous V hVm hVc D hVnorm
  have hTime T := bounded_process_time_expectation V hVm hVc D hVnorm T
  let I := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (σ j) (hσa j) (hσc j)
  have hIm j : Martingale (I j) ℱ P := continuousLocalIto_martingale_of_memLp
    (hB j) ℱ (hBa j) (hind j) (σ j) (hσa j) (hσc j)
    (fun T => horizonIntegrand_memLp_two ℱ (σ j) (hσa j) (hσc j) (C j) T (hσb j))
  have hImean j T : (∫ ω, I j T ω ∂P) = 0 := by
    have h := (hIm j).setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    exact h.symm.trans ((integral_congr_ae (continuousLocalIto_zero_time
      (hB j) ℱ (hBa j) (hind j) (σ j) (hσa j) (hσc j))).trans (integral_zero Ω ℝ))
  have hSumInt T : Integrable (fun ω => ∑ j, I j T ω) P :=
    integrable_finsetSum _ fun j _ => (hIm j).integrable T
  have hSumMean T : (∫ ω, ∑ j, I j T ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (hIm j).integrable T)]
    simp only [hImean, Finset.sum_const_zero]
  have hDrift : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) ≤
        c * ∫ r in Ioc (0 : ℝ) (T : ℝ), V r.toNNReal ω := by
    filter_upwards [hAc, hVc, haV] with ω hac hvc hav
    intro T
    rw [← integral_const_mul]
    apply integral_mono_ae
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hac.comp continuous_real_toNNReal).intervalIntegrable 0 T)
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hvc.comp continuous_real_toNNReal).intervalIntegrable 0 T)).const_mul c
    · exact Filter.Eventually.of_forall fun r => hav r.toNNReal
  have hE (T : ℝ≥0) : (∫ ω, V T ω ∂P) ≤
      c * ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, V r.toNNReal ω ∂P) := by
    have hb : ∀ᵐ ω ∂P, V T ω ≤ c *
        (∫ r in Ioc (0 : ℝ) (T : ℝ), V r.toNNReal ω) + ∑ j, I j T ω := by
      filter_upwards [hVI, hV0, hDrift] with ω hi hz hd
      have h := hi T
      change V T ω - V 0 ω - _ = ∑ j, I j T ω at h
      simp only [Pi.zero_apply] at hz
      rw [hz] at h
      linarith only [h, hd T]
    have h := integral_mono_ae (hVint T) (((hTime T).1.const_mul c).add (hSumInt T)) hb
    simp only [Pi.add_apply] at h
    rw [integral_add ((hTime T).1.const_mul c) (hSumInt T), integral_const_mul,
      (hTime T).2, hSumMean T, add_zero] at h
    exact h
  have hFixed T : V T =ᵐ[P] 0 := by
    let f := fun r : ℝ => ∫ ω, V r.toNNReal ω ∂P
    have hfc : Continuous f := hMeanCont.comp continuous_real_toNNReal
    have hfn (r : ℝ) : 0 ≤ f r := integral_nonneg_of_ae (hVb.mono fun _ h => (h r.toNNReal).1)
    have hbound r (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) :
        f r ≤ 0 + c * (∫ u in (0 : ℝ)..r, f u) := by
      rw [zero_add, intervalIntegral.integral_of_le hr.1]
      have h := hE r.toNNReal
      simpa only [Real.coe_toNNReal r hr.1, f] using h
    have hg := continuous_volterra_le_exp f hfc 0 c (T : ℝ) (le_refl 0) hc
      (fun r _ => hfn r) hbound (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    have hm : (∫ ω, V T ω ∂P) = 0 := by
      have hnn : 0 ≤ ∫ ω, V T ω ∂P := by simpa only [f, Real.toNNReal_coe] using hfn T
      have hle : (∫ ω, V T ω ∂P) ≤ 0 := by simpa only [zero_mul, f, Real.toNNReal_coe] using hg
      exact le_antisymm hle hnn
    exact (integral_eq_zero_iff_of_nonneg_ae (hVb.mono fun _ h => (h T).1) (hVint T)).mp hm
  exact continuous_process_indistinguishable V (fun _ _ => 0) hVc
    (Filter.Eventually.of_forall fun _ => continuous_const) hFixed

end MatrixBougerol.BoundedNonnegativeSDEGronwall
