import ISDE.Characteristic.EnhancedParticleResidual
import ISDE.Characteristic.PositiveTimeMass

/-! The literal drift primitive of (13), on particle paths. Its
measurable continuous version will be used in the joint weak-solution law. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Interval NNReal

namespace ISDE

theorem measurable_infiniteDrift (η : ℝ) (i : ℕ) : Measurable (infiniteDrift η i) := by
  have h (j : ℕ) : Measurable (fun x : WPlus => x.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  unfold infiniteDrift
  exact ((h i).const_mul (-(η/2))).add (Measurable.tsum (fun j => by
    unfold interaction
    by_cases he : j = i
    · simpa only [ite_eq_left he] using (measurable_const : Measurable (fun _ : WPlus => (0:ℝ)))
    · simp only [ite_eq_right he]
      exact ((h i).mul (h j)).div ((h i).sub (h j))))

 
noncomputable def projectedDriftRate (η : ℝ) (i : ℕ) (p : Path WPlus) (r : ℝ) : ℝ :=
  infiniteDrift η i (p r.toNNReal)

private theorem measurable_uncurry_projectedDriftRate (η : ℝ) (i : ℕ) :
    Measurable (uncurry (projectedDriftRate η i)) :=
  (measurable_infiniteDrift η i).comp
    (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable

private theorem measurableSet_projectedDriftRate_intervalIntegrable (η : ℝ) (i : ℕ) (a b : ℝ) :
    MeasurableSet {p | IntervalIntegrable (projectedDriftRate η i p) volume a b} := by
  have he : {p | IntervalIntegrable (projectedDriftRate η i p) volume a b} =
      {p | ∫⁻ r in uIoc a b, ‖projectedDriftRate η i p r‖ₑ < ∞} := by
    ext p
    change IntervalIntegrable (projectedDriftRate η i p) volume a b ↔ _
    rw [intervalIntegrable_iff, IntegrableOn, Integrable, hasFiniteIntegral_iff_enorm]
    exact and_iff_right ((measurable_uncurry_projectedDriftRate η i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [he]
  exact measurableSet_lt (measurable_uncurry_projectedDriftRate η i).enorm.lintegral_prod_right'
    measurable_const

/-- Transport locally integrable drift to the exact pushed state law
using a countable exhaustion of real time intervals. -/
theorem ae_projectedDriftRate_intervalIntegrable_map {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (V : Ω → Path WPlus) (hV : Measurable V) (η : ℝ) (i : ℕ)
    (h : ∀ᵐ w ∂μ, ∀ a b, IntervalIntegrable (projectedDriftRate η i (V w)) volume a b) :
    ∀ᵐ p ∂μ.map V, ∀ a b, IntervalIntegrable (projectedDriftRate η i p) volume a b := by
  have hint (n : ℕ) :
      ∀ᵐ p ∂μ.map V, IntervalIntegrable (projectedDriftRate η i p) volume (-(n:ℝ)) n :=
    (ae_map_iff hV.aemeasurable (measurableSet_projectedDriftRate_intervalIntegrable η i _ _)).mpr
      (h.mono fun _ hw => hw _ _)
  filter_upwards [ae_all_iff.mpr hint] with p hp a b
  obtain ⟨n,hn⟩ := exists_nat_gt (max |a| |b|)
  apply (hp n).mono_set
  rw [uIcc_of_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n) : -(n:ℝ) ≤ n)]
  apply uIcc_subset_Icc
  · exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|], by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  · exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|], by linarith [le_abs_self b, le_max_right |a| |b|]⟩

noncomputable def projectedParticleResidual (η : ℝ) (i : ℕ) (t : Time) (p : Path WPlus) : ℝ :=
  (p t).val i - (p 0).val i - ∫ r in (0:ℝ)..(t:ℝ), projectedDriftRate η i p r

theorem measurable_projectedParticleResidual (η : ℝ) (i : ℕ) (t : Time) :
    Measurable (projectedParticleResidual η i t) := by
  have h (s : Time) : Measurable (fun p : Path WPlus => (p s).val i) :=
    ((measurable_pi_apply i).comp measurable_subtype_coe).comp (ContinuousMap.measurable_eval s)
  have hI : Measurable (fun p => ∫ r in Ioc (0:ℝ) (t:ℝ), projectedDriftRate η i p r) :=
    ((measurable_uncurry_projectedDriftRate η i).stronglyMeasurable.integral_prod_right').measurable
  have he : projectedParticleResidual η i t = fun p =>
      (p t).val i - (p 0).val i - ∫ r in Ioc (0:ℝ) (t:ℝ), projectedDriftRate η i p r := by
    funext p
    rw [projectedParticleResidual, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [he]
  exact ((h t).sub (h 0)).sub hI

theorem continuous_projectedParticleResidual (η : ℝ) (i : ℕ) (p : Path WPlus)
    (hI : ∀ a b, IntervalIntegrable (projectedDriftRate η i p) volume a b) :
    Continuous (fun t => projectedParticleResidual η i t p) :=
  (((continuous_apply i).comp (continuous_subtype_val.comp p.continuous)).sub continuous_const).sub
    ((intervalIntegral.continuous_primitive hI 0).comp continuous_subtype_val)

/-- Removing the zero-surplus Lebesgue primitive identifies the exact
residual read from the projected state with the enhanced residual. -/
theorem projectedParticleResidual_projectPath_eq (η : ℝ) (i : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) (t : Time)
    (h₀ : massTimeIntegral (fun s => excessParticleMass (p s)) t = 0) :
    projectedParticleResidual η i t (projectPath p) = enhancedParticleResidual η i t p := by
  have he := massTimeIntegral_enhancedParticleDrift_eq_infiniteDrift η i p hp t h₀
  change (particles (p t)).val i - (particles (p 0)).val i -
      massTimeIntegral (fun s => infiniteDrift η i (particles (p s))) t =
    (particles (p t)).val i - (particles (p 0)).val i -
      massTimeIntegral (fun s => enhancedParticleDrift η i (p s)) t
  rw [he]

end ISDE
