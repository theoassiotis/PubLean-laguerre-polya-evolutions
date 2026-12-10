module

public import Mathlib.Probability.Kernel.Composition.ParallelComp

/-! Keep a stopped-past parameter alongside the conditional future law. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A law identity on every initial event also determines the full joint
law with any initially measurable parameter, such as residual time. -/
theorem map_parameter_future_eq_bind
    {Ω H D E : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace H] [MeasurableSpace D] [MeasurableSpace E]
    {P : @Measure Ω m} [IsFiniteMeasure P] (h₀ : m₀ ≤ m)
    {v : Ω → H} {y : Ω → D} {W : Ω → E}
    (hv : Measurable[m₀] v) (hy : Measurable[m] y) (hW : Measurable[m] W)
    (K : Kernel D E) [IsMarkovKernel K]
    (hLaw : ∀ {A : Set Ω}, MeasurableSet[m₀] A →
      @Measure.map Ω E m _ W (@Measure.restrict Ω m P A) =
        (@Measure.map Ω D m _ y (@Measure.restrict Ω m P A)).bind K)
    {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    @Measure.map Ω (H × E) m _ (fun ω => (v ω, W ω)) (@Measure.restrict Ω m P A) =
      (@Measure.map Ω (H × D) m _ (fun ω => (v ω, y ω)) (@Measure.restrict Ω m P A)).bind
        ((Kernel.id : Kernel H H) ∥ₖ K) := by
  let : MeasurableSpace Ω := m
  have hv' : Measurable v := hv.mono h₀ le_rfl
  apply Measure.ext_prod
  intro S V hS hV
  have hA' : MeasurableSet[m₀] (v ⁻¹' S ∩ A) := (hv hS).inter hA
  have h := congrArg (fun ν : Measure E => ν V) (hLaw hA')
  rw [Measure.map_apply hW hV, Measure.restrict_apply (hW hV),
    Measure.bind_apply hV K.measurable.aemeasurable,
    lintegral_map (K.measurable_coe hV) hy] at h
  rw [Measure.map_apply (hv'.prodMk hW) (hS.prod hV),
    Measure.restrict_apply ((hv'.prodMk hW) (hS.prod hV)),
    Measure.bind_apply (hS.prod hV) ((Kernel.id : Kernel H H) ∥ₖ K).measurable.aemeasurable,
    lintegral_map (((Kernel.id : Kernel H H) ∥ₖ K).measurable_coe (hS.prod hV)) (hv'.prodMk hy)]
  have hl : (fun ω => (v ω,W ω)) ⁻¹' (S ×ˢ V) ∩ A = W ⁻¹' V ∩ (v ⁻¹' S ∩ A) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  rw [hl, h]
  have hEq (ω : Ω) : ((Kernel.id : Kernel H H) ∥ₖ K) (v ω, y ω) (S ×ˢ V) =
      (v ⁻¹' S).indicator (fun z => K (y z) V) ω := by
    rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ hS]
    by_cases hω : v ω ∈ S <;> simp [hω, Set.indicator]
  simp_rw [hEq]
  rw [lintegral_indicator (hv' hS), Measure.restrict_restrict (hv' hS)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
