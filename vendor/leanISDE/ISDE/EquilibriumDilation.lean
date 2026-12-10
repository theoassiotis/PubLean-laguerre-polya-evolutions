import ISDE.ExactEquilibriumLift

/-! Dilation of the enhanced state, exact mass graph and finite embeddings. -/

open Filter MeasureTheory
open scoped NNReal Topology

namespace ISDE

/-- A common nonnegative dilation of every particle coordinate. -/
def dilateParticles (c : ℝ≥0) (x : WPlus) : WPlus :=
  ⟨fun i => (c : ℝ) * x.val i,
    fun _ _ hij => mul_le_mul_of_nonneg_left (x.property.1 hij) c.coe_nonneg,
    fun i => mul_nonneg c.coe_nonneg (x.property.2 i)⟩

theorem continuous_dilateParticles (c : ℝ≥0) : Continuous (dilateParticles c) :=
  (continuous_pi fun i => continuous_const.mul
    ((continuous_apply i).comp (continuous_subtype_val : Continuous (fun x : WPlus => x.val)))).subtype_mk _

/-- State dilation uses the same multiplier for the particle row and its trace. -/
def dilateEnhanced (c : ℝ≥0) (a : OmegaPlus) : OmegaPlus :=
  ⟨(dilateParticles c (particles a), c * gamma a), fun n => by
    change ∑ i ∈ Finset.range n, (c : ℝ) * (particles a).val i ≤ (c : ℝ) * (gamma a : ℝ)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (a.property n) c.coe_nonneg⟩

theorem continuous_dilateEnhanced (c : ℝ≥0) : Continuous (dilateEnhanced c) :=
  (((continuous_dilateParticles c).comp continuous_particles).prodMk
    (continuous_const.mul continuous_gamma)).subtype_mk _

theorem mass_dilateParticles (c : ℝ≥0) (x : WPlus) :
    mass (dilateParticles c x) = (c : ℝ) * mass x := tsum_mul_left

theorem isEquilibriumLift_map_dilate {ν : ProbabilityMeasure WPlus}
    {μ : ProbabilityMeasure OmegaPlus} (h : IsEquilibriumLift ν μ) (c : ℝ≥0) :
    IsEquilibriumLift (ν.map (dilateParticles c)) (μ.map (dilateEnhanced c)) := by
  constructor
  · apply (ae_map_iff (continuous_dilateEnhanced c).measurable.aemeasurable
      measurableSet_massIsExact).mpr
    filter_upwards [h.1] with a ha
    change mass (dilateParticles c (particles a)) = (c : ℝ) * (gamma a : ℝ)
    rw [mass_dilateParticles, ha]
  · rw [← h.2]
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.toMeasure.map (dilateEnhanced c)).map particles =
      (μ.toMeasure.map particles).map (dilateParticles c)
    rw [Measure.map_map continuous_particles.measurable (continuous_dilateEnhanced c).measurable,
      Measure.map_map (continuous_dilateParticles c).measurable continuous_particles.measurable]
    rfl

/-- Dilation of the finite row in its unscaled coordinates. -/
def dilateFiniteRow {N : ℕ} (c : ℝ≥0) (x : WFin N) : WFin N :=
  ⟨fun i => (c : ℝ) * x.val i,
    fun _ _ hij => mul_le_mul_of_nonneg_left (x.property.1 hij) c.coe_nonneg,
    fun i => mul_nonneg c.coe_nonneg (x.property.2 i)⟩

theorem continuous_dilateFiniteRow {N : ℕ} (c : ℝ≥0) :
    Continuous (dilateFiniteRow (N := N) c) :=
  (continuous_pi fun i => continuous_const.mul
    ((continuous_apply i).comp (continuous_subtype_val :
      Continuous (fun x : WFin N => x.val)))).subtype_mk _

theorem embedUnscaled_dilateFiniteRow {N : ℕ} (c : ℝ≥0) (x : WFin N) :
    embedUnscaled (dilateFiniteRow c x) = dilateEnhanced c (embedUnscaled x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change pad (scaleFiniteRow (dilateFiniteRow c x)) i =
      (c : ℝ) * pad (scaleFiniteRow x) i
    by_cases hi : i < N
    · simp only [pad, hi, dite_true]
      change ((c : ℝ) * x.val ⟨i, hi⟩) / (N : ℝ) = (c : ℝ) * (x.val ⟨i, hi⟩ / (N : ℝ))
      rw [mul_div_assoc]
    · simp [pad, hi]
  · apply Subtype.ext
    change (gamma (embedUnscaled (dilateFiniteRow c x)) : ℝ) =
      (c : ℝ) * (gamma (embedUnscaled x) : ℝ)
    rw [gamma_embedUnscaled, gamma_embedUnscaled]
    change (∑ i : Fin N, (c : ℝ) * x.val i) / (N : ℝ) =
      (c : ℝ) * ((∑ i : Fin N, x.val i) / (N : ℝ))
    rw [← Finset.mul_sum, mul_div_assoc]

theorem map_dilate_embedUnscaled {N : ℕ} (c : ℝ≥0) (ν : ProbabilityMeasure (WFin N)) :
    (ν.map (dilateFiniteRow c)).map embedUnscaled =
      (ν.map embedUnscaled).map (dilateEnhanced c) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ν.toMeasure.map (dilateFiniteRow c)).map embedUnscaled =
    (ν.toMeasure.map embedUnscaled).map (dilateEnhanced c)
  rw [Measure.map_map continuous_embedUnscaled.measurable (continuous_dilateFiniteRow c).measurable,
    Measure.map_map (continuous_dilateEnhanced c).measurable continuous_embedUnscaled.measurable]
  congr 1
  exact funext (embedUnscaled_dilateFiniteRow c)

/-- Passing to the enhanced boundary under a fixed dilation commutes with the
rank scaling in (41) and weak convergence. -/
theorem tendsto_map_embedUnscaled_dilated {μ : ProbabilityMeasure OmegaPlus}
    (m : ∀ n : ℕ, ProbabilityMeasure (WFin (n + 1)))
    (h : Tendsto (fun n => (m n).map embedUnscaled) atTop (𝓝 μ)) (c : ℝ≥0) :
    Tendsto (fun n => ((m n).map (dilateFiniteRow c)).map embedUnscaled) atTop
      (𝓝 (μ.map (dilateEnhanced c))) := by
  simp_rw [map_dilate_embedUnscaled]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_dilateEnhanced c)


/-- A particle law with a positive top point cannot be invariant under a
strict contraction of every coordinate. -/
theorem map_dilateParticles_ne_of_ae_top_pos {ν : ProbabilityMeasure WPlus}
    {c : ℝ≥0} (hc : c < 1) (hν : ∀ᵐ x ∂ν.toMeasure, 0 < x.val 0) :
    ν.map (dilateParticles c) ≠ ν := by
  intro hEq
  let f (x : WPlus) := Real.exp (-x.val 0)
  let g := f ∘ dilateParticles c
  have hf : Continuous f :=
    Real.continuous_exp.comp (((continuous_apply 0).comp continuous_subtype_val).neg)
  have hg : Continuous g := hf.comp (continuous_dilateParticles c)
  have hfi : Integrable f ν.toMeasure := by
    apply (integrable_const (1 : ℝ)).mono' hf.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (x.property.2 0))
  have hgi : Integrable g ν.toMeasure := by
    apply (integrable_const (1 : ℝ)).mono' hg.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖f (dilateParticles c x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((dilateParticles c x).property.2 0))
  have hfg : ∀ᵐ x ∂ν.toMeasure, f x < g x := by
    filter_upwards [hν] with x hx
    apply Real.exp_lt_exp.mpr
    change -(x.val 0) < -((c : ℝ) * x.val 0)
    have h := mul_lt_mul_of_pos_right (show (c : ℝ) < 1 from hc) hx
    simpa using neg_lt_neg h
  have hSupport : Function.support (fun x => g x - f x) =ᵐ[ν.toMeasure] Set.univ := by
    filter_upwards [hfg] with x hx
    simp [Function.mem_support, (sub_pos.mpr hx).ne']
  have hpos : 0 < ∫ x, g x - f x ∂ν.toMeasure := by
    apply (integral_pos_iff_support_of_nonneg_ae
      (hfg.mono fun x hx => sub_nonneg.mpr hx.le) (hgi.sub hfi)).mpr
    rw [measure_congr hSupport, measure_univ]
    exact zero_lt_one
  have hi : (∫ x, g x ∂ν.toMeasure) = ∫ x, f x ∂ν.toMeasure := by
    calc
      _ = ∫ x, f x ∂(ν.map (dilateParticles c)).toMeasure :=
        (integral_map (continuous_dilateParticles c).measurable.aemeasurable
          hf.measurable.aestronglyMeasurable).symm
      _ = _ := by rw [hEq]
  rw [integral_sub hgi hfi, hi, sub_self] at hpos
  exact lt_irrefl _ hpos

end ISDE
