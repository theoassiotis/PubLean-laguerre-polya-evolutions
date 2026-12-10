import ISDE.Characteristic.EmbeddedResidualMartingales
import ISDE.Characteristic.EnhancedParticleResidual
import ISDE.PathConvergence

/-! Continuity, past measurability and trace estimates for the brackets in
§4.2 of arXiv:2408.00717v2. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE

private noncomputable def bracketDensityPath (i j : ℕ) (p : Path OmegaPlus) : Path ℝ :=
  if i = j then particleCoordinatePath i p * particleCoordinatePath j p else 0

private theorem bracketDensityPath_apply (i j : ℕ) (p : Path OmegaPlus) (t : Time) :
    bracketDensityPath i j p t = if i = j then (particles (p t)).val i * (particles (p t)).val j else 0 := by
  by_cases h : i = j <;> simp [bracketDensityPath,h]

private theorem continuous_bracketDensityPath (i j : ℕ) : Continuous (bracketDensityPath i j) := by
  change Continuous (fun p : Path OmegaPlus =>
    if i = j then particleCoordinatePath i p * particleCoordinatePath j p else 0)
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact (continuous_particleCoordinatePath i).mul (continuous_particleCoordinatePath j)
  · simp only [ite_eq_right h]
    exact continuous_const

/-- Each enhanced bracket has a continuous time path, for every enhanced
particle path. -/
theorem continuous_enhancedParticleBracket_in_time (i j : ℕ) (p : Path OmegaPlus) :
    Continuous (fun t => enhancedParticleBracket i j t p) := by
  have hc : Continuous (fun r : ℝ => bracketDensityPath i j p r.toNNReal) :=
    (bracketDensityPath i j p).continuous.comp continuous_real_toNNReal
  have h : Continuous (fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ), bracketDensityPath i j p r.toNNReal) :=
    (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable (μ := volume) a b) 0).comp
      continuous_subtype_val
  simpa only [enhancedParticleBracket,bracketDensityPath_apply] using h

/-- Compact-open path convergence gives compact-uniform convergence of the
quadratic covariance primitives, with no separation hypothesis. -/
theorem tendstoUniformlyOn_enhancedParticleBracket (i j : ℕ) (p : Path OmegaPlus)
    (pN : ℕ → Path OmegaPlus) (hP : Tendsto pN atTop (𝓝 p)) (T : Time) :
    TendstoUniformlyOn (fun n t => enhancedParticleBracket i j t (pN n))
      (fun t => enhancedParticleBracket i j t p) atTop (Icc 0 T) := by
  let f (q : Path OmegaPlus) (r : ℝ) := bracketDensityPath i j q r.toNNReal
  have hC (q : Path OmegaPlus) : Continuous (f q) :=
    (bracketDensityPath i j q).continuous.comp continuous_real_toNNReal
  have hD := ((continuous_bracketDensityPath i j).tendsto p).comp hP
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hD)
    (Icc 0 T) isCompact_Icc
  have hS : Icc (0 : ℝ) (T : ℝ) ⊆ Real.toNNReal ⁻¹' Icc (0 : Time) T := by
    intro r hr
    exact ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hF : TendstoUniformlyOn (fun n => f (pN n)) (f p) atTop (Icc (0 : ℝ) (T : ℝ)) :=
    (hU.comp Real.toNNReal).mono hS
  have hI := uniform_integralPrimitive_of_eventually_continuousOn T hF
    (Eventually.of_forall fun n => (hC (pN n)).continuousOn) (hC p).continuousOn
  simpa only [f,enhancedParticleBracket,bracketDensityPath_apply] using hI

/-- The trace bound through the terminal observation bounds the literal
covariance primitive. The observation time may itself have been stopped. -/
theorem norm_enhancedParticleBracket_le_of_trace_bound (i j : ℕ) (p : Path OmegaPlus) (t : Time)
    {R : ℝ} (hTrace : ∀ u ≤ t, (gamma (p u) : ℝ) ≤ R) :
    ‖enhancedParticleBracket i j t p‖ ≤ R^2 * (t : ℝ) := by
  have hR : 0 ≤ R := (gamma (p 0)).coe_nonneg.trans (hTrace 0 bot_le)
  have hParticle (u : Time) (hu : u ≤ t) (k : ℕ) : ‖(particles (p u)).val k‖ ≤ R := by
    have hNonneg := (particles (p u)).property.2 k
    rw [Real.norm_of_nonneg hNonneg]
    exact (le_mul_of_one_le_left hNonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))).trans
      ((rank_mul_particle_le_gamma (p u) k).trans (hTrace u hu))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (C := R^2)
    (f := fun r => if i = j then (particles (p r.toNNReal)).val i * (particles (p r.toNNReal)).val j else 0) (by
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      by_cases hij : i = j
      · simp only [ite_eq_left hij,norm_mul]
        exact (mul_le_mul (hParticle _ hrt i) (hParticle _ hrt j) (norm_nonneg _) hR).trans_eq (pow_two R).symm
      · simp [hij,sq_nonneg])
  simpa only [enhancedParticleBracket,sub_zero,abs_of_nonneg t.coe_nonneg] using h

/-- Restricting to the stopped prefix leaves the bracket observation intact. -/
theorem enhancedParticleBracket_stopPathAtTime (i j : ℕ) (t : Time) (p : Path OmegaPlus) :
    enhancedParticleBracket i j t (stopPathAtTime p t) = enhancedParticleBracket i j t p := by
  unfold enhancedParticleBracket
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  simp only [stopPathAtTime_apply,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

/-- The covariance primitive is adapted to the natural enhanced path filtration. -/
theorem stronglyAdapted_enhancedParticleBracket (i j : ℕ) :
    StronglyAdapted pathFiltration (enhancedParticleBracket i j) := by
  intro t
  have hm : Measurable (enhancedParticleBracket i j t) :=
    (measurable_uncurry_enhancedParticleBracket i j).comp (measurable_const.prodMk measurable_id)
  have h := (hm.comp (measurable_stopPathAtTime_pathFiltration (E := OmegaPlus) t)).stronglyMeasurable
  have he : enhancedParticleBracket i j t ∘ (fun p => stopPathAtTime p t) =
      enhancedParticleBracket i j t := funext (enhancedParticleBracket_stopPathAtTime i j t)
  rwa [he] at h

end ISDE
