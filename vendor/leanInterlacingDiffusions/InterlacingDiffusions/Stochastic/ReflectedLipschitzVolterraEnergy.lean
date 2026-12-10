module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzContraction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Actual coefficient energy with a continuous time-dependent moment profile.
The bounded-process Fubini and drift variation argument adapts the checked
Laguerre PicardCoefficientEnergy/PicardDriftVariation declarations in the bundled LaguerreEvolution library. 
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma bounded_lipschitz_coefficient_time_energy_profile {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ → ℝ) (L C : ℝ≥0) (hf : LipschitzWith L f) (hfb : ∀ z, ‖f z‖ ≤ (C : ℝ))
    (Y Z : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ t, MemLp (Y t) 2 P) (hZ2 : ∀ t, MemLp (Z t) 2 P)
    (g : ℝ → ℝ) (hg : Continuous g) (T : ℝ≥0)
    (hR : ∀ s ≤ T, (∫ ω, (Y s ω - Z s ω) ^ 2 ∂P) ≤ g s) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2) ∂P) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2 ∂P) ∧
    (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2 ∂P) ≤
      (L : ℝ) ^ 2 * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r) := by
  let D := fun t ω => f (Y t ω) - f (Z t ω)
  let Q := fun t ω => D t ω ^ 2
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hYa t)).sub (hf.continuous.comp_stronglyMeasurable (hZa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hYc, hZc] with ω hy hz
    exact (hf.continuous.comp hy).sub (hf.continuous.comp hz)
  have hDb (t ω) : ‖D t ω‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hfb (Y t ω), hfb (Z t ω)])
  have hQm (t) : AEStronglyMeasurable (Q t) P := ((hDa t).mono (ℱ.le t)).aestronglyMeasurable.pow 2
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := hDc.mono fun _ h => h.pow 2
  have hQb : ∀ᵐ ω ∂P, ∀ t, ‖Q t ω‖ ≤ (((2 * C) ^ 2 : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      simpa only [Q, norm_pow, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat] using
        pow_le_pow_left₀ (norm_nonneg _) (hDb t ω) 2
  obtain ⟨hi, he⟩ := bounded_process_time_expectation Q hQm hQc ((2 * C) ^ 2) hQb T
  refine ⟨hi, he, ?_⟩
  have hmc := bounded_process_expectation_continuous Q hQm hQc ((2 * C) ^ 2) hQb
  have hmi : IntegrableOn (fun r : ℝ => ∫ ω, Q r.toNNReal ω ∂P) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hmc.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hgi : IntegrableOn (fun r : ℝ => (L : ℝ) ^ 2 * g r) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((continuous_const.mul hg).intervalIntegrable 0 T)
  have hm := integral_mono_ae hmi hgi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs : (∫ ω, (Y r.toNNReal ω - Z r.toNNReal ω) ^ 2 ∂P) ≤ g r := by
      simpa only [Real.coe_toNNReal _ hr.1.le] using
        (hR r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    exact (lipschitz_mean_square_le f L hf (Y r.toNNReal) (Z r.toNNReal) (hY2 _) (hZ2 _)).2.trans
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))
  simpa only [Q, D, integral_const_mul] using hm

lemma bounded_lipschitz_drift_variation_profile {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ → ℝ) (L C : ℝ≥0) (hf : LipschitzWith L f) (hfb : ∀ z, ‖f z‖ ≤ (C : ℝ))
    (Y Z : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ t, MemLp (Y t) 2 P) (hZ2 : ∀ t, MemLp (Z t) 2 P)
    (g : ℝ → ℝ) (hg : Continuous g) (T : ℝ≥0)
    (hR : ∀ s ≤ T, (∫ ω, (Y s ω - Z s ω) ^ 2 ∂P) ≤ g s) :
    let V := adaptedTimePrimitive (fun t ω => ‖f (Y t ω) - f (Z t ω)‖) T
    MemLp V 2 P ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (L : ℝ) ^ 2 * T * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖∫ r in Ioc (0 : ℝ) (t : ℝ), f (Y r.toNNReal ω) - f (Z r.toNNReal ω)‖ ≤ V ω := by
  dsimp only
  let D := fun t ω => f (Y t ω) - f (Z t ω)
  let N := fun t ω => ‖D t ω‖
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hYa t)).sub (hf.continuous.comp_stronglyMeasurable (hZa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hYc, hZc] with ω hy hz
    exact (hf.continuous.comp hy).sub (hf.continuous.comp hz)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hDc.mono fun _ h => h.norm
  have hNb : ∀ᵐ ω ∂P, ∀ t, ‖N t ω‖ ≤ ((2 * C : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => by
      simp only [N, norm_norm]
      exact (norm_sub_le _ _).trans (by
        change ‖f (Y t ω)‖ + ‖f (Z t ω)‖ ≤ 2 * (C : ℝ)
        linarith [hfb (Y t ω), hfb (Z t ω)])
  have hV2 := adaptedTimePrimitive_memLp_two P ℱ N (fun t => (hDa t).norm) hNc (2 * C) hNb T
  obtain ⟨hi, he, hb⟩ := bounded_lipschitz_coefficient_time_energy_profile ℱ f L C hf hfb Y Z hYa hZa hYc hZc hY2 hZ2 g hg T hR
  have hpoint : ∀ᵐ ω ∂P, (adaptedTimePrimitive N T ω) ^ 2 ≤
      (T : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω ^ 2 := by
    filter_upwards [hNc, hNb] with ω hc hbω
    rw [adaptedTimePrimitive_eq_integral N ω hc T]
    have htime : MemLp (fun r : ℝ => N r.toNNReal ω) 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      apply (memLp_const (((2 * C : ℝ≥0) : ℝ))).of_le
        (hc.comp continuous_real_toNNReal).aestronglyMeasurable
      exact Eventually.of_forall fun r => by
        simpa only [Function.comp_def, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 * C : ℝ≥0) : ℝ))] using hbω r.toNNReal
    have hs := sq_integral_le_realMeasure_mul_integral_sq (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) _ htime
    have hvol : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).real univ = T := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal T.coe_nonneg]
    simpa only [hvol, N, Real.norm_eq_abs, sq_abs] using hs
  refine ⟨hV2, ?_, ?_⟩
  · calc
      _ ≤ ∫ ω, (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω ^ 2) ∂P :=
        integral_mono_ae hV2.integrable_sq (hi.const_mul _) hpoint
      _ = (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, D r.toNNReal ω ^ 2 ∂P) := by rw [integral_const_mul, he]
      _ ≤ (T : ℝ) * ((L : ℝ) ^ 2 * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r)) := mul_le_mul_of_nonneg_left hb T.coe_nonneg
      _ = _ := by ring
  · filter_upwards [hDc] with ω hc t ht
    rw [adaptedTimePrimitive_eq_integral N ω hc.norm T]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_set
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hc.norm.comp continuous_real_toNNReal).intervalIntegrable 0 T)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩

end InterlacingDiffusions.Stochastic
