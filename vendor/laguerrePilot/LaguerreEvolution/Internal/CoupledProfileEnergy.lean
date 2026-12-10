module

public import LaguerreEvolution.Internal.CoupledMeanSquareBounds
public import LaguerreEvolution.Internal.ItoCutoffEnergy
import Mathlib.Tactic

/-! Actual coupled time and drift energies for continuous error profiles.
The finite dimension factor and the actual time integral are retained. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_lipschitz_coupled_profile_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L C : ℝ≥0) (hf : LipschitzWith L f) (hfb : ∀ z, ‖f z‖ ≤ (C : ℝ))
    (Y Z : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P) (hZ2 : ∀ i t, MemLp (fun ω => Z t ω i) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (Y s ω i - Z s ω i) ^ 2 ∂P) ≤ w s) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2) ∂P) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2 ∂P) ∧
    (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2 ∂P) ≤
      (L : ℝ) ^ 2 * (n : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) := by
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
  have hwi : IntegrableOn (fun r : ℝ => w r.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hw.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hm := integral_mono_ae hmi (hwi.const_mul ((L : ℝ) ^ 2 * (n : ℝ))) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hsum : (∑ i, ∫ ω, (Y r.toNNReal ω i - Z r.toNNReal ω i) ^ 2 ∂P) ≤ (n : ℝ) * w r.toNNReal := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
          hR i r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    have he := (lipschitz_vector_input_mean_square_le n f L hf (Y r.toNNReal) (Z r.toNNReal)
      (fun i => hY2 i _) (fun i => hZ2 i _)).2
    exact he.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (sq_nonneg (L : ℝ))))
  rw [integral_const_mul] at hm
  simpa only [Q, D] using hm

set_option backward.isDefEq.respectTransparency false in
lemma bounded_lipschitz_coupled_profile_drift_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L C : ℝ≥0) (hf : LipschitzWith L f) (hfb : ∀ z, ‖f z‖ ≤ (C : ℝ))
    (Y Z : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P) (hZ2 : ∀ i t, MemLp (fun ω => Z t ω i) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (Y s ω i - Z s ω i) ^ 2 ∂P) ≤ w s) :
    MemLp (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) 2 P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), f (Y r.toNNReal ω) - f (Z r.toNNReal ω)) ^ 2 ∂P) ≤
      (L : ℝ) ^ 2 * (n : ℝ) * T * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) := by
  let D := fun t ω => f (Y t ω) - f (Z t ω)
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hYa t)).sub (hf.continuous.comp_stronglyMeasurable (hZa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hYc, hZc] with ω hy hz
    exact (hf.continuous.comp hy).sub (hf.continuous.comp hz)
  have hDb : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ ((2 * C : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      change ‖f (Y t ω) - f (Z t ω)‖ ≤ 2 * (C : ℝ)
      exact (norm_sub_le _ _).trans (by linarith [hfb (Y t ω), hfb (Z t ω)])
  have hA2 := (memLp_congr_ae ((adaptedTimePrimitive_spec P D hDc).1.mono fun _ h => h T)).mp
    (adaptedTimePrimitive_memLp_two P ℱ D hDa hDc (2 * C) hDb T)
  obtain ⟨hi, he, hb⟩ := bounded_lipschitz_coupled_profile_energy ℱ n f L C hf hfb Y Z hYa hZa hYc hZc hY2 hZ2 w hw T hR
  refine ⟨hA2, ?_⟩
  have hpoint : ∀ᵐ ω ∂P, (∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω) ^ 2 ≤
      (T : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω ^ 2 := by
    filter_upwards [hDc, hDb] with ω hc hbω
    have htime : MemLp (fun r : ℝ => D r.toNNReal ω) 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      apply (memLp_const (((2 * C : ℝ≥0) : ℝ))).of_le
        (hc.comp continuous_real_toNNReal).aestronglyMeasurable
      exact Eventually.of_forall fun r => by
        simpa only [Function.comp_def, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 * C : ℝ≥0) : ℝ))] using hbω r.toNNReal
    have hs := sq_integral_le_realMeasure_mul_integral_sq (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) _ htime
    have hvol : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).real univ = T := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal T.coe_nonneg]
    simpa only [hvol] using hs
  calc
    _ ≤ ∫ ω, (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω ^ 2) ∂P :=
      integral_mono_ae hA2.integrable_sq (hi.const_mul _) hpoint
    _ = (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, D r.toNNReal ω ^ 2 ∂P) := by rw [integral_const_mul, he]
    _ ≤ (T : ℝ) * ((L : ℝ) ^ 2 * (n : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal)) := mul_le_mul_of_nonneg_left hb T.coe_nonneg
    _ = _ := by ring

end LaguerreGeneral.Internal
