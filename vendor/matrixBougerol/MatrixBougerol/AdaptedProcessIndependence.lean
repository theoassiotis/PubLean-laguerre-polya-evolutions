module

public import MatrixBougerol.WholePathMeasurability

/-! Whole-process independence inherited from the natural driver filtration.
Only measurable sigma-algebra inclusions are used. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal

namespace MatrixBougerol.AdaptedProcessIndependence

open FiniteBrownianFiltration WholePathMeasurability

/-- The entire path of an adapted process is measurable for its entire driver
path sigma algebra, with the usual product measurable structure on paths. -/
theorem measurable_wholeProcess
    {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {W : ι → ℝ≥0 → Ω → ℝ} (mW : ∀ i t, Measurable (W i t))
    (X : ℝ≥0 → Ω → E) (hXa : StronglyAdapted (naturalFiltration mW) X) :
    @Measurable Ω (ℝ≥0 → E)
      (MeasurableSpace.comap (fun ω (p : ι × ℝ≥0) => W p.1 p.2 ω) inferInstance)
      inferInstance (fun ω t => X t ω) := by
  apply (@measurable_pi_iff Ω ℝ≥0 (fun _ => E)
    (MeasurableSpace.comap (fun ω (p : ι × ℝ≥0) => W p.1 p.2 ω) inferInstance)
    (fun _ => inferInstance) (fun ω t => X t ω)).mpr
  intro t
  exact (stronglyMeasurable_wholePath mW X hXa t).measurable

/-- Independence of the whole driver from a random object implies independence
of the whole path of every process strongly adapted to its natural filtration.
No probability, moment, or Brownian hypothesis is required. -/
theorem indepFun_wholeProcess
    {Ω ι E V : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace V] {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (mW : ∀ i t, Measurable (W i t))
    (X : ℝ≥0 → Ω → E) (hXa : StronglyAdapted (naturalFiltration mW) X)
    (Y : Ω → V)
    (hWY : IndepFun (fun ω (p : ι × ℝ≥0) => W p.1 p.2 ω) Y P) :
    IndepFun (fun ω t => X t ω) Y P := by
  apply indep_of_indep_of_le_left hWY
  exact measurable_iff_comap_le.mp (measurable_wholeProcess mW X hXa)

/-- Processes strongly adapted to the natural filtrations of independent whole
drivers have independent whole paths. No additional solution-independence
premise is assumed. -/
theorem indepFun_two_wholeProcesses
    {Ω ι κ E F : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Fintype κ]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PseudoMetrizableSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} {B : κ → ℝ≥0 → Ω → ℝ}
    (mW : ∀ i t, Measurable (W i t)) (mB : ∀ i t, Measurable (B i t))
    (X : ℝ≥0 → Ω → E) (hXa : StronglyAdapted (naturalFiltration mW) X)
    (Y : ℝ≥0 → Ω → F) (hYa : StronglyAdapted (naturalFiltration mB) Y)
    (hWB : IndepFun (fun ω (p : ι × ℝ≥0) => W p.1 p.2 ω)
      (fun ω (p : κ × ℝ≥0) => B p.1 p.2 ω) P) :
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P := by
  apply indep_of_indep_of_le_right (indepFun_wholeProcess mW X hXa _ hWB)
  exact measurable_iff_comap_le.mp (measurable_wholeProcess mB Y hYa)

end MatrixBougerol.AdaptedProcessIndependence
