module

public import GLNSpde.Boundary.PositiveGLFixedTimeTightness

/-! Integrating compact-local uniform projection approximation under tight
finite enhanced laws. The tightness premise is explicit in this generic lemma. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal BoundedContinuousFunction
namespace GLNSpde
open Draft

/-- Uniform approximation on normalized mass sublevels passes to tight
families of actual finite probabilities. -/
theorem glPositiveFiniteOrbitalLaw_integral_approx (k : ℕ)
    (ρ : (m : ℕ) → ProbabilityMeasure (WPlus (k+m+1)))
    (hT : IsTightMeasureSet (range (fun m =>
      ((ρ m).map glFiniteEnhancedRow : Measure UpsilonPlus)))) (f : WPlus (k+1) →ᵇ ℝ) :
    Tendsto (fun m => ∫ x,
      ((∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))) -
        (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)))
      ∂(ρ m : Measure (WPlus (k+m+1)))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4*‖f‖+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨K, hK, htail⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT)
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨R, hR⟩ := (hK.image (continuous_snd.comp continuous_subtype_val)).bddAbove
  filter_upwards [glPositiveFiniteOrbitalLaw_uniform_mass k f R (ε/2) (half_pos hε)] with m hm
  let U : Set (WPlus (k+m+1)) := glFiniteEnhancedRow ⁻¹' K
  have hU : MeasurableSet U := hK.measurableSet.preimage continuous_glFiniteEnhancedRow.measurable
  let e (x : WPlus (k+m+1)) :=
    (∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))) -
      (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))
  have hec : Continuous e :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      (continuous_glPositiveDownRowKernel k m)).sub
    (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      (continuous_glPositiveOrbitalBoundaryLink k)).comp continuous_glFiniteEnhancedRow)
  have heb (x : WPlus (k+m+1)) : ‖e x‖ ≤ 2*‖f‖ := by
    have h₁ : ‖∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))‖ ≤ ‖f‖ :=
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => f.norm_coe_le_norm y)).trans_eq (by simp)
    have h₂ : ‖∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)‖ ≤ ‖f‖ :=
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => f.norm_coe_le_norm y)).trans_eq (by simp)
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hei : Integrable e (ρ m : Measure (WPlus (k+m+1))) :=
    (integrable_const (2*‖f‖)).mono' hec.measurable.aestronglyMeasurable (ae_of_all _ heb)
  have ht : (ρ m : Measure (WPlus (k+m+1))).real Uᶜ ≤ δ := by
    have h := htail _ (mem_range_self m)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_glFiniteEnhancedRow.measurable
      hK.measurableSet.compl] at h
    have hh := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ.le, preimage_compl] using hh
  have hi : ‖∫ x in U, e x ∂(ρ m : Measure (WPlus (k+m+1)))‖ ≤ ε/2 := by
    apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x hx => ?_)).trans
    · exact (mul_le_mul_of_nonneg_left measureReal_le_one (half_pos hε).le).trans_eq (mul_one _)
    · change |e x| ≤ ε/2
      exact (hm x (hR (mem_image_of_mem _ hx))).le
  have ho : ‖∫ x in Uᶜ, e x ∂(ρ m : Measure (WPlus (k+m+1)))‖ ≤ 2*‖f‖*δ :=
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => heb x)).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have hd : 2*‖f‖*δ < ε/2 := by
    have heq : 2*‖f‖*δ = (2*‖f‖*ε)/(4*‖f‖+1) := by dsimp [δ]; ring
    rw [heq]
    apply (div_lt_iff₀ (by positivity : 0 < 4*‖f‖+1)).mpr
    nlinarith
  rw [dist_zero_right]
  change ‖∫ x, e x ∂(ρ m : Measure (WPlus (k+m+1)))‖ < ε
  rw [← integral_add_compl hU hei]
  exact (norm_add_le _ _).trans (add_le_add hi ho) |>.trans_lt (by linarith)

end GLNSpde
