module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMProduct

/-! Signed bounded integrals for cofinal finite-product killing laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A coordinatewise inequality of measures also orders their finite
product measures, including subprobabilities of unequal masses. -/
theorem measure_pi_le_of_coordinate_le {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {μ ν : ∀ i, Measure (E i)} (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  have hO : OuterMeasure.pi (fun i => (μ i).toOuterMeasure) ≤
      OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    apply OuterMeasure.le_boundedBy.mpr
    intro s
    exact (OuterMeasure.boundedBy_le s).trans (Finset.prod_le_prod fun i _ => h i _)
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.pi, Measure.pi, toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  exact hO s

/-- Ordered finite measures with convergent total mass have convergent
integrals against every bounded measurable signed test. -/
theorem tendsto_integral_of_le_and_mass_convergence
    {E : Type*} [MeasurableSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν] (hle : ∀ n, μ n ≤ ν)
    (hMass : Tendsto (fun n => μ n univ) atTop (𝓝 (ν univ)))
    (f : E → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hi (τ : Measure E) [IsFiniteMeasure τ] : Integrable f τ :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  have hm : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν univ)).tendsto.comp hMass
  have hBound (n : ℕ) : ‖(∫ x, f x ∂μ n) - ∫ x, f x ∂ν‖ ≤
      C * (ν.real univ - (μ n).real univ) := by
    have hs : (∫ x, f x ∂ν) = (∫ x, f x ∂(ν - μ n)) + ∫ x, f x ∂μ n := by
      conv_lhs => rw [← Measure.sub_add_cancel_of_le (hle n)]
      exact integral_add_measure (hi _) (hi _)
    calc
      _ = ‖∫ x, f x ∂(ν - μ n)‖ := by rw [hs, sub_add_eq_sub_sub_swap, sub_self, zero_sub, norm_neg]
      _ ≤ C * (ν - μ n).real univ := norm_integral_le_of_norm_le_const (ae_of_all _ hC)
      _ = _ := by
        rw [measureReal_def, Measure.sub_apply MeasurableSet.univ (hle n),
          ENNReal.toReal_sub_of_le (hle n univ) (measure_ne_top ν univ)]
        rfl
  have hR : Tendsto (fun n => C * (ν.real univ - (μ n).real univ)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_const_nhds (x := ν.real univ)).sub hm)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hR
  simpa only [dist_eq_norm] using hBound n

/-- Coordinatewise killed-mass convergence and measure domination give
signed-test convergence of actual independent product laws. -/
theorem tendsto_integral_pi_of_coordinate_le_and_mass_convergence
    {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : ℕ → ∀ i, Measure (E i)} {ν : ∀ i, Measure (E i)}
    [∀ n i, IsFiniteMeasure (μ n i)] [∀ i, IsFiniteMeasure (ν i)]
    (hle : ∀ n i, μ n i ≤ ν i)
    (hMass : ∀ i, Tendsto (fun n => μ n i univ) atTop (𝓝 (ν i univ)))
    (f : (∀ i, E i) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂Measure.pi (μ n)) atTop (𝓝 (∫ x, f x ∂Measure.pi ν)) := by
  apply tendsto_integral_of_le_and_mass_convergence (fun n => measure_pi_le_of_coordinate_le (hle n))
    _ f hf C hC
  simp only [Measure.pi_univ]
  exact ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
    (fun i _ => hMass i) (fun i _ => measure_ne_top (ν i) univ)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
