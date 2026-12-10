module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryExhaustion
public import InterlacingDiffusions.Kernel.KilledTimeContinuity

/-! Right continuity of signed tests of the actual killed lifetime law,
including strict killing at an atom of the lifetime. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def liveTest {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → ℝ)
    (g : ℝ →ᵇ ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω}.indicator (fun ω => g (X t.toNNReal ω)) ω

private theorem liveTest_rightContinuous {Ω : Type*} (τ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (g : ℝ →ᵇ ℝ) (t : ℝ) (ω : Ω)
    (hX : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ContinuousAt (fun r => X r ω) s) :
    Tendsto (fun s => liveTest τ X g s ω) (𝓝[>] t) (𝓝 (liveTest τ X g t ω)) := by
  by_cases ht : (t.toNNReal : WithTop ℝ≥0) < τ ω
  · have hv : {s : ℝ | (s.toNNReal : WithTop ℝ≥0) < τ ω} ∈ 𝓝 t :=
      (isOpen_lt (WithTop.continuous_coe.comp continuous_real_toNNReal) continuous_const).mem_nhds ht
    have hC : ContinuousAt (fun s : ℝ => g (X s.toNNReal ω)) t :=
      g.continuous.continuousAt.comp ((hX t.toNNReal ht).comp continuous_real_toNNReal.continuousAt)
    have hm : ω ∈ {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω} := ht
    rw [liveTest, indicator_of_mem hm]
    apply (hC.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds hv] with s hs
    have hmem : ω ∈ {ω | (s.toNNReal : WithTop ℝ≥0) < τ ω} := hs
    exact (indicator_of_mem hmem (fun ω => g (X s.toNNReal ω))).symm
  · have hm : ω ∉ {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω} := ht
    rw [liveTest, indicator_of_notMem hm]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : t.toNNReal ≤ s.toNNReal := Real.toNNReal_mono (le_of_lt hs)
    have hmem : ω ∉ {ω | (s.toNNReal : WithTop ℝ≥0) < τ ω} :=
      not_lt_of_ge ((not_lt.mp ht).trans (WithTop.coe_le_coe.mpr hts))
    exact (indicator_of_notMem hmem (fun ω => g (X s.toNNReal ω))).symm

/-- A bounded continuous test of a strict-survival marginal is right
continuous from sample continuity at live times. -/
theorem integral_killedMeasure_rightContinuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (g : ℝ →ᵇ ℝ)
    (hτ : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω})
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun s => X s ω) t)
    (t : ℝ) :
    Tendsto (fun s => ∫ y, g y ∂Measure.map (X s.toNNReal)
      (P.restrict {ω | (s.toNNReal : WithTop ℝ≥0) < τ ω})) (𝓝[>] t)
      (𝓝 (∫ y, g y ∂Measure.map (X t.toNNReal)
      (P.restrict {ω | (t.toNNReal : WithTop ℝ≥0) < τ ω}))) := by
  have he (s : ℝ) : (∫ y, g y ∂Measure.map (X s.toNNReal)
      (P.restrict {ω | (s.toNNReal : WithTop ℝ≥0) < τ ω})) =
        ∫ ω, liveTest τ X g s ω ∂P := by
    rw [integral_map (hXm s.toNNReal).aemeasurable g.continuous.aestronglyMeasurable,
      ← integral_indicator (hτ s.toNNReal)]
    rfl
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
  · exact Eventually.of_forall fun s =>
      ((g.continuous.measurable.comp (hXm s.toNNReal)).indicator (hτ s.toNNReal)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ {ω | (s.toNNReal : WithTop ℝ≥0) < τ ω}
      · simpa only [liveTest, indicator_of_mem hω] using g.norm_coe_le_norm (X s.toNNReal ω)
      · simp only [liveTest, indicator_of_notMem hω, norm_zero, norm_nonneg]
  · exact integrable_const _
  · exact hXc.mono fun ω hω => liveTest_rightContinuous τ X g t ω hω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- Right continuity of the actual real-start lifetime test at every
observation time after composing time with its nonnegative part. -/
theorem integral_realStartKernel_rightContinuous (x t : ℝ) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun s => ∫ y, g y ∂F.realStartKernel R (x, s.toNNReal)) (𝓝[>] t)
      (𝓝 (∫ y, g y ∂F.realStartKernel R (x, t.toNNReal))) := by
  by_cases hx : x ∈ I
  · have he (s : ℝ) : F.realStartKernel R (x, s.toNNReal) =
        (F.interior ⟨x, hx⟩).killedLaw s.toNNReal :=
      F.realStartKernel_apply_of_mem R (x, s.toNNReal) hx
    simp_rw [he]
    let L := F.interior ⟨x, hx⟩
    exact integral_killedMeasure_rightContinuous L.lifetime L.path g
      (fun s => by
        apply ℱ.le s
        exact L.survival_measurableSet s)
      (fun s => ((L.path_adapted s).mono (ℱ.le s)).measurable)
      L.path_continuousAt_before_lifetime t
  · have he (s : ℝ) : F.realStartKernel R (x, s.toNNReal) = 0 :=
      F.realStartKernel_apply_of_notMem R (x, s.toNNReal) hx
    simp_rw [he, integral_zero_measure]
    exact tendsto_const_nhds

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
