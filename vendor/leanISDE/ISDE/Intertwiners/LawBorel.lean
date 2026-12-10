import OrbitalBeta.Foundations.ExtremalLawBorel
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The Borel sigma algebra of weak convergence on probability measures
is the evaluation sigma algebra used for kernels. This is the topology
compatibility required in Definition 2.3 of arXiv:2408.00717v2. -/

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ISDE

open OrbitalBeta.Foundations

private theorem tendsto_closed_measure_approx {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure Y) {F : Set Y} (hF : IsClosed F) :
    Tendsto (fun j : ℕ => ∫⁻ y, (thickenedIndicator (Nat.one_div_pos_of_nat (n := j)) F y : ℝ≥0∞)
      ∂(μ : Measure Y)) atTop (𝓝 ((μ : Measure Y) F)) :=
  tendsto_lintegral_thickenedIndicator_of_isClosed _ hF (fun _ => Nat.one_div_pos_of_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat

private theorem weak_countability_and_borel_le_evaluation {Y : Type*}
    [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    SecondCountableTopology (ProbabilityMeasure Y) ∧
      borel (ProbabilityMeasure Y) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure Y)) := by
  let : Countable (countableBasis Y) := (countable_countableBasis Y).to_subtype
  let I := Finset (countableBasis Y) × ℕ
  let U (T : Finset (countableBasis Y)) := finiteBasisUnion Y T
  let hU (T : Finset (countableBasis Y)) : IsOpen (U T) := isOpen_finiteBasisUnion Y T
  let g (i : I) : Y →ᵇ ℝ≥0 :=
    thickenedIndicator (Nat.one_div_pos_of_nat (n := i.2)) (U i.1)ᶜ
  let E (μ : ProbabilityMeasure Y) (i : I) : ℝ≥0∞ :=
    ∫⁻ y, g i y ∂(μ : Measure Y)
  let tWeak : TopologicalSpace (ProbabilityMeasure Y) := inferInstance
  let t := TopologicalSpace.induced E (inferInstance : TopologicalSpace (I → ℝ≥0∞))
  have ht : tWeak = t := by
    apply le_antisymm
    · letI : TopologicalSpace (ProbabilityMeasure Y) := tWeak
      exact (continuous_iff_le_induced (t₁ := tWeak) (f := E)).mp (continuous_pi fun i =>
        ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (g i))
    · apply (continuous_id_iff_le (t := t) (t' := tWeak)).mp
      haveI : @FirstCountableTopology (ProbabilityMeasure Y) t :=
        firstCountableTopology_induced _ _ E
      apply @SeqContinuous.continuous (ProbabilityMeasure Y) (ProbabilityMeasure Y) t tWeak _
      intro μs μ h
      apply (tendsto_probabilityMeasure_iff_finiteBasisUnion μs μ).mpr
      intro T
      have hT := hU T
      change (μ : Measure Y) (U T) ≤
        liminf (fun n => (μs n : Measure Y) (U T)) atTop
      apply le_measure_liminf_of_limsup_measure_compl_le hT.measurableSet
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_closed_measure_approx μ hT.isClosed_compl)
      intro j
      have hE : Tendsto (fun n => E (μs n)) atTop (𝓝 (E μ)) := by
        exact (tendsto_comap_iff.mp (by simpa only [nhds_induced] using h))
      have hJ := tendsto_pi_nhds.mp hE (T,j)
      change limsup (fun n => (μs n : Measure Y) (U T)ᶜ) atTop ≤ E μ (T,j)
      rw [← hJ.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun n =>
        measure_le_lintegral_thickenedIndicator _ hT.isClosed_compl.measurableSet _)
  have hm : Measurable E := measurable_pi_iff.mpr fun i =>
    (Measure.measurable_lintegral ((ENNReal.continuous_coe.comp (g i).continuous).measurable)).comp
      measurable_subtype_coe
  constructor
  · change @SecondCountableTopology (ProbabilityMeasure Y) tWeak
    rw [ht]
    exact secondCountableTopology_induced _ _ E
  · change @borel (ProbabilityMeasure Y) tWeak ≤ _
    rw [ht]
    change @borel (ProbabilityMeasure Y) (TopologicalSpace.induced E _) ≤ _
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact hm.comap_le

private theorem evaluation_le_borel_weak {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure Y)) ≤ borel (ProbabilityMeasure Y) := by
  letI : MeasurableSpace (ProbabilityMeasure Y) := borel (ProbabilityMeasure Y)
  letI : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  have h : Measurable (fun μ : ProbabilityMeasure Y => (μ : Measure Y)) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := {F : Set Y | IsClosed F})
      (by rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed
    intro F hF
    apply measurable_of_tendsto_metrizable
      (f := fun j (μ : ProbabilityMeasure Y) => ∫⁻ y,
        (thickenedIndicator (Nat.one_div_pos_of_nat (n := j)) F y : ℝ≥0∞) ∂(μ : Measure Y))
    · intro j
      exact (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (thickenedIndicator (Nat.one_div_pos_of_nat (n := j)) F)).measurable
    · exact tendsto_pi_nhds.mpr fun μ => tendsto_closed_measure_approx μ hF
  exact h.comap_le

/-- For any second-countable, pseudo-metrizable Borel state space, weak
Borel sets of probability laws coincide with the Giry evaluation sets. -/
theorem borel_probabilityMeasure_eq_evaluation (Y : Type*) [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    borel (ProbabilityMeasure Y) = (inferInstance : MeasurableSpace (ProbabilityMeasure Y)) := by
  let : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  exact le_antisymm weak_countability_and_borel_le_evaluation.2 evaluation_le_borel_weak

theorem secondCountableTopology_probabilityMeasure (Y : Type*) [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    SecondCountableTopology (ProbabilityMeasure Y) := by
  let : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  exact weak_countability_and_borel_le_evaluation.1

end ISDE
