module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzVolterraEnergy
import Mathlib.Tactic

/-! Actual time energy and drift variation for bounded localized state paths and
continuous coefficients of linear growth. The constants do not depend on the
state bound, which is used only for integrability and Fubini. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma linear_growth_sq_le (f : ℝ → ℝ) (C : ℝ≥0)
    (hf : ∀ x, ‖f x‖ ≤ (C : ℝ) * (1 + |x|)) (x : ℝ) :
    (f x)^2 ≤ 2 * (C : ℝ)^2 * (1 + x^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  simp only [Real.norm_eq_abs, sq_abs, mul_pow] at h
  have ha : |x|^2 = x^2 := sq_abs x
  have hq := mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg (|x| - 1))
  nlinarith

/-- The actual coefficient energy is bounded by the actual state moment
integral. Boundedness of Y supplies finite integrals, not a moment conclusion. -/
lemma bounded_linear_growth_time_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ → ℝ) (C K : ℝ≥0) (hf : Continuous f)
    (hfg : ∀ x, ‖f x‖ ≤ (C : ℝ) * (1 + |x|))
    (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYb : ∀ᵐ ω ∂P, ∀ t, ‖Y t ω‖ ≤ (K : ℝ)) (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), (f (Y r.toNNReal ω))^2) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), (f (Y r.toNNReal ω))^2) ∂P) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (f (Y r.toNNReal ω))^2 ∂P) ∧
    (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (f (Y r.toNNReal ω))^2 ∂P) ≤
      2 * (C : ℝ)^2 * ((T : ℝ) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (Y r.toNNReal ω)^2 ∂P) := by
  let D := fun t ω => f (Y t ω)
  let Q := fun t ω => (D t ω)^2
  have hDa : StronglyAdapted ℱ D := fun t => hf.comp_stronglyMeasurable (hYa t)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hYc.mono fun _ h => hf.comp h
  have hDb : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ ((C * (1 + K) : ℝ≥0) : ℝ) := by
    filter_upwards [hYb] with ω hω t
    exact (hfg _).trans (by
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
      have hy : |Y t ω| ≤ (K : ℝ) := by simpa only [Real.norm_eq_abs] using hω t
      exact mul_le_mul_of_nonneg_left (by linarith : 1 + |Y t ω| ≤ 1 + (K : ℝ)) C.coe_nonneg)
  have hQm (t) : AEStronglyMeasurable (Q t) P := ((hDa t).mono (ℱ.le t)).aestronglyMeasurable.pow 2
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := hDc.mono fun _ h => h.pow 2
  have hQb : ∀ᵐ ω ∂P, ∀ t, ‖Q t ω‖ ≤ (((C * (1 + K))^2 : ℝ≥0) : ℝ) := by
    filter_upwards [hDb] with ω hω t
    simpa only [Q, norm_pow, NNReal.coe_pow] using pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
  obtain ⟨hi, he⟩ := bounded_process_time_expectation Q hQm hQc ((C * (1 + K))^2) hQb T
  have hY2 (t) : MemLp (Y t) 2 P := by
    apply (memLp_const (K : ℝ)).of_le (((hYa t).mono (ℱ.le t)).aestronglyMeasurable)
    filter_upwards [hYb] with ω hω
    simpa only [Real.norm_of_nonneg K.coe_nonneg] using hω t
  have hD2 (t) : MemLp (D t) 2 P := by
    apply (memLp_const ((C * (1 + K) : ℝ≥0) : ℝ)).of_le
      (((hDa t).mono (ℱ.le t)).aestronglyMeasurable)
    filter_upwards [hDb] with ω hω
    simpa only [Real.norm_of_nonneg (C * (1 + K)).coe_nonneg] using hω t
  have hYqm (t) : AEStronglyMeasurable (fun ω => (Y t ω)^2) P :=
    (((hYa t).mono (ℱ.le t)).aestronglyMeasurable).pow 2
  have hYqc : ∀ᵐ ω ∂P, Continuous (fun t => (Y t ω)^2) := hYc.mono fun _ h => h.pow 2
  have hYqb : ∀ᵐ ω ∂P, ∀ t, ‖(Y t ω)^2‖ ≤ ((K^2 : ℝ≥0) : ℝ) := by
    filter_upwards [hYb] with ω hω t
    simpa only [norm_pow, NNReal.coe_pow] using pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
  have hmean := bounded_process_expectation_continuous Q hQm hQc _ hQb
  have hYmean := bounded_process_expectation_continuous (fun t ω => (Y t ω)^2) hYqm hYqc _ hYqb
  have hmi : IntegrableOn (fun r : ℝ => ∫ ω, Q r.toNNReal ω ∂P) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hmean.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hYi : IntegrableOn (fun r : ℝ => ∫ ω, (Y r.toNNReal ω)^2 ∂P) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hYmean.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  refine ⟨hi, he, ?_⟩
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ), 2 * (C : ℝ)^2 * (1 + ∫ ω, (Y r.toNNReal ω)^2 ∂P) := by
      apply integral_mono hmi ((integrable_const 1).add hYi |>.const_mul _)
      intro r
      calc
        _ ≤ ∫ ω, 2 * (C : ℝ)^2 * (1 + (Y r.toNNReal ω)^2) ∂P := by
          apply integral_mono (hD2 _).integrable_sq (((integrable_const 1).add (hY2 _).integrable_sq).const_mul _)
          intro ω
          exact linear_growth_sq_le f C hfg _
        _ = _ := by rw [integral_const_mul, integral_add (integrable_const _) (hY2 _).integrable_sq]; simp
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hYi]
      simp [Real.volume_real_Ioc_of_le T.coe_nonneg]

/-- Actual total drift variation controls every time primitive on the prefix;
its L² bound uses only linear-growth constants and the actual state moments. -/
lemma bounded_linear_growth_drift_variation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ → ℝ) (C K : ℝ≥0) (hf : Continuous f)
    (hfg : ∀ x, ‖f x‖ ≤ (C : ℝ) * (1 + |x|))
    (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYb : ∀ᵐ ω ∂P, ∀ t, ‖Y t ω‖ ≤ (K : ℝ)) (T : ℝ≥0) :
    let V := adaptedTimePrimitive (fun t ω => ‖f (Y t ω)‖) T
    MemLp V 2 P ∧
      (∫ ω, (V ω)^2 ∂P) ≤ 2 * (C : ℝ)^2 * T * ((T : ℝ) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (Y r.toNNReal ω)^2 ∂P) ∧
      (∀ᵐ ω ∂P, 0 ≤ V ω ∧ ∀ t ≤ T,
        ‖∫ r in Ioc (0 : ℝ) (t : ℝ), f (Y r.toNNReal ω)‖ ≤ V ω) := by
  dsimp only
  let D := fun t ω => f (Y t ω)
  let N := fun t ω => ‖D t ω‖
  have hDa : StronglyAdapted ℱ D := fun t => hf.comp_stronglyMeasurable (hYa t)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hYc.mono fun _ h => hf.comp h
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hDc.mono fun _ h => h.norm
  have hNb : ∀ᵐ ω ∂P, ∀ t, ‖N t ω‖ ≤ ((C * (1 + K) : ℝ≥0) : ℝ) := by
    filter_upwards [hYb] with ω hω t
    simp only [N, norm_norm]
    exact (hfg _).trans (by
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
      have hy : |Y t ω| ≤ (K : ℝ) := by simpa only [Real.norm_eq_abs] using hω t
      exact mul_le_mul_of_nonneg_left (by linarith : 1 + |Y t ω| ≤ 1 + (K : ℝ)) C.coe_nonneg)
  have hV2 := adaptedTimePrimitive_memLp_two P ℱ N (fun t => (hDa t).norm) hNc _ hNb T
  obtain ⟨hi, he, hb⟩ := bounded_linear_growth_time_energy ℱ f C K hf hfg Y hYa hYc hYb T
  have hpoint : ∀ᵐ ω ∂P, (adaptedTimePrimitive N T ω)^2 ≤
      (T : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), (D r.toNNReal ω)^2 := by
    filter_upwards [hNc, hNb] with ω hc hbω
    rw [adaptedTimePrimitive_eq_integral N ω hc T]
    have htime : MemLp (fun r : ℝ => N r.toNNReal ω) 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      apply (memLp_const (((C * (1 + K) : ℝ≥0) : ℝ))).of_le
        (hc.comp continuous_real_toNNReal).aestronglyMeasurable
      exact Eventually.of_forall fun r => by
        simpa only [Function.comp_def, Real.norm_of_nonneg (C * (1 + K)).coe_nonneg] using hbω r.toNNReal
    have hs := sq_integral_le_realMeasure_mul_integral_sq (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) _ htime
    have hvol : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).real univ = T := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal T.coe_nonneg]
    simpa only [hvol, N, Real.norm_eq_abs, sq_abs] using hs
  refine ⟨hV2, ?_, ?_⟩
  · calc
      _ ≤ ∫ ω, (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), (D r.toNNReal ω)^2) ∂P :=
        integral_mono_ae hV2.integrable_sq (hi.const_mul _) hpoint
      _ = (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (D r.toNNReal ω)^2 ∂P) := by rw [integral_const_mul, he]
      _ ≤ (T : ℝ) * (2 * (C : ℝ)^2 * ((T : ℝ) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (Y r.toNNReal ω)^2 ∂P)) := mul_le_mul_of_nonneg_left hb T.coe_nonneg
      _ = _ := by ring
  · filter_upwards [hDc] with ω hc
    have hnon : 0 ≤ adaptedTimePrimitive N T ω := by
      rw [adaptedTimePrimitive_eq_integral N ω hc.norm T]
      exact integral_nonneg fun _ => norm_nonneg _
    refine ⟨hnon, ?_⟩
    intro t ht
    rw [adaptedTimePrimitive_eq_integral N ω hc.norm T]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_set
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hc.norm.comp continuous_real_toNNReal).intervalIntegrable 0 T)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩

end InterlacingDiffusions.Stochastic
