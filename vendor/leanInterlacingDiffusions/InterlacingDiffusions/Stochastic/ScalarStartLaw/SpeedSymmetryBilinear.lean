module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryExhaustion

/-! Weighted bilinear tests of subprobability kernels, with the integrability
and convergence estimates needed for actual scalar speed symmetry. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A starting-point weighted test of the actual killed transitions. -/
def killedBilinear (I : Set ℝ) (K : Kernel (ℝ × ℝ≥0) ℝ)
    (w : ℝ → ℝ) (g : ℝ →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ x in I, w x * ∫ y, g y ∂K (x, t.toNNReal)

private theorem stronglyMeasurable_killedTerminal
    (K : Kernel (ℝ × ℝ≥0) ℝ) (g : ℝ →ᵇ ℝ) :
    StronglyMeasurable (fun q : ℝ × ℝ => ∫ y, g y ∂K (q.1, q.2.toNNReal)) :=
  (g.continuous.measurable.stronglyMeasurable.integral_kernel (κ := K)).comp_measurable
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

theorem killedBilinear_measurable {I : Set ℝ} (K : Kernel (ℝ × ℝ≥0) ℝ)
    {w : ℝ → ℝ} (hw : IntegrableOn w I) (g : ℝ →ᵇ ℝ) :
    Measurable (killedBilinear I K w g) := by
  let w' := hw.aestronglyMeasurable.mk w
  have hwm : StronglyMeasurable w' := hw.aestronglyMeasurable.stronglyMeasurable_mk
  have he : killedBilinear I K w g = killedBilinear I K w' g := by
    funext t
    apply integral_congr_ae
    filter_upwards [hw.aestronglyMeasurable.ae_eq_mk] with x hx
    change w x = w' x at hx
    rw [hx]
  rw [he]
  exact (((hwm.comp_measurable measurable_fst).mul
    (stronglyMeasurable_killedTerminal K g)).integral_prod_left'
      (μ := volume.restrict I)).measurable

theorem killedBilinear_norm_le {I : Set ℝ} (K : Kernel (ℝ × ℝ≥0) ℝ)
    (hK : ∀ q, K q univ ≤ 1) {w : ℝ → ℝ} (hw : IntegrableOn w I)
    (g : ℝ →ᵇ ℝ) (t : ℝ) :
    ‖killedBilinear I K w g t‖ ≤ (∫ x in I, ‖w x‖) * ‖g‖ := by
  rw [killedBilinear, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.norm.mul_const ‖g‖)
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_boundedContinuous_le_of_mass_le_one _ (hK (x, t.toNNReal)) g) (norm_nonneg _)

theorem killedBilinear_timeIntegral_swap {I : Set ℝ} (K : Kernel (ℝ × ℝ≥0) ℝ)
    (hK : ∀ q, K q univ ≤ 1) {w : ℝ → ℝ} (hw : IntegrableOn w I)
    (g : ℝ →ᵇ ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    (∫ t, killedBilinear I K w g t ∂ρ) =
      ∫ x in I, w x * ∫ t, (∫ y, g y ∂K (x, t.toNNReal)) ∂ρ := by
  have hi : Integrable (fun q : ℝ × ℝ => w q.1 * ∫ y, g y ∂K (q.1, q.2.toNNReal))
      ((volume.restrict I).prod ρ) :=
    (hw.comp_fst ρ).mul_bdd (stronglyMeasurable_killedTerminal K g).aestronglyMeasurable
      (Eventually.of_forall fun q =>
        norm_integral_boundedContinuous_le_of_mass_le_one _ (hK (q.1, q.2.toNNReal)) g)
  unfold killedBilinear
  calc
    _ = ∫ x in I, ∫ t, w x * ∫ y, g y ∂K (x, t.toNNReal) ∂ρ :=
      (integral_integral_swap (μ := volume.restrict I) (ν := ρ)
        (f := fun x t => w x * ∫ y, g y ∂K (x, t.toNNReal)) hi).symm
    _ = _ := by simp only [integral_const_mul]

/-- Convergence of bilateral tests follows by domination in the starting
point, even on the unbounded interval or for signed terminal tests. -/
theorem killedBilinear_tendsto
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {I : Set ℝ}
    (K : ι → Kernel (ℝ × ℝ≥0) ℝ) (K₀ : Kernel (ℝ × ℝ≥0) ℝ)
    (hK : ∀ i q, K i q univ ≤ 1)
    {w : ℝ → ℝ} (hw : IntegrableOn w I) (g : ℝ →ᵇ ℝ) (t : ℝ)
    (hLim : ∀ᵐ x ∂volume.restrict I,
      Tendsto (fun i => ∫ y, g y ∂K i (x, t.toNNReal)) L
        (𝓝 (∫ y, g y ∂K₀ (x, t.toNNReal)))) :
    Tendsto (fun i => killedBilinear I (K i) w g t) L
      (𝓝 (killedBilinear I K₀ w g t)) := by
  unfold killedBilinear
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖ * ‖g‖)
  · exact Eventually.of_forall fun i =>
      hw.aestronglyMeasurable.mul (((stronglyMeasurable_killedTerminal (K i) g).comp_measurable (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable)
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_boundedContinuous_le_of_mass_le_one _ (hK i (x, t.toNNReal)) g) (norm_nonneg _)
  · exact hw.norm.mul_const ‖g‖
  · exact hLim.mono fun x hx => hx.const_mul (w x)

/-- Right continuity of the terminal tests passes under a spatial integral
with an integrable starting-point weight. -/
theorem killedBilinear_rightContinuous {I : Set ℝ} (K : Kernel (ℝ × ℝ≥0) ℝ)
    (hK : ∀ q, K q univ ≤ 1) {w : ℝ → ℝ} (hw : IntegrableOn w I)
    (g : ℝ →ᵇ ℝ) (t : ℝ)
    (hR : ∀ᵐ x ∂volume.restrict I,
      Tendsto (fun s => ∫ y, g y ∂K (x, s.toNNReal)) (𝓝[>] t)
        (𝓝 (∫ y, g y ∂K (x, t.toNNReal)))) :
    Tendsto (killedBilinear I K w g) (𝓝[>] t) (𝓝 (killedBilinear I K w g t)) := by
  unfold killedBilinear
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖ * ‖g‖)
  · exact Eventually.of_forall fun s =>
      hw.aestronglyMeasurable.mul (((stronglyMeasurable_killedTerminal K g).comp_measurable (measurable_id.prodMk (measurable_const (a := s)))).aestronglyMeasurable)
  · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_boundedContinuous_le_of_mass_le_one _ (hK (x, s.toNNReal)) g) (norm_nonneg _)
  · exact hw.norm.mul_const ‖g‖
  · exact hR.mono fun x hx => hx.const_mul (w x)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
