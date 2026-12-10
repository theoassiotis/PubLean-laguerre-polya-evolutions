module

public import InterlacingDiffusions.Reflection.GlobalSkorokhodMap
public import LaguerreEvolution.Internal.ItoL2Extension
public import LaguerreEvolution.Internal.PredictableStepApproximation
import Mathlib.Tactic

/-! Actual reflected additive-noise paths from supplied continuous admissible
path data. The deterministic global map constructs the solution; no solution
witness is a hypothesis. The constant-one Brownian terminal is identified
through the actual pinned elementary L² integral, from the bundled LaguerreEvolution library. All-omega path data and its exact
Brownian increment representation are explicit; no Brownian version or
almost-sure data repair is constructed here. 
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*}

def additiveReflectedPath (D : Ω → Reflection.GlobalData) : ℝ≥0 → Ω → ℝ :=
  fun t ω => Reflection.globalMap (D ω) t

def additiveReflectedLower (D : Ω → Reflection.GlobalData) : Ω → StieltjesFunction ℝ≥0 :=
  fun ω => (Reflection.globalSolution (D ω)).lowerPush

def additiveReflectedUpper (D : Ω → Reflection.GlobalData) : Ω → StieltjesFunction ℝ≥0 :=
  fun ω => (Reflection.globalSolution (D ω)).upperPush

/-- The actual canonical integral of one on (0,T] equals the Brownian
increment, by the checked elementary predictable-interval interface. -/
theorem canonical_brownian_increment {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (T : ℝ≥0) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => (1 : ℝ)) T ∧
        (fun ω => B T ω - B 0 ω) =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H := by
  let q : PredictableInterval ℱ P := {
    start := 0
    stop := T
    ordered := zero_le
    coefficient := fun _ => 1
    measurable := stronglyMeasurable_const
    squareIntegrable := memLp_const (1 : ℝ) }
  let H := intervalInputInClosure ℱ P (Finsupp.single q 1)
  have hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun _ _ => (1 : ℝ)) T := by
    have hc := intervalInputCombination_coeFn ℱ P (Finsupp.single q 1)
    have he : intervalInputFunctionCombination ℱ P (Finsupp.single q 1) =
        horizonIntegrand (fun _ _ => (1 : ℝ)) T := by
      funext z
      simp only [intervalInputFunctionCombination, Finsupp.linearCombination_single, one_smul]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) (T : ℝ)
      · simp [predictableIntervalFunction, q, horizonIntegrand, itoTimeWindow, hz]
      · simp [predictableIntervalFunction, q, horizonIntegrand, itoTimeWindow, hz]
    rw [he] at hc
    exact hc
  refine ⟨H, hH, ?_⟩
  change (fun ω => B T ω - B 0 ω) =ᵐ[P]
    itoTerminalIsometry hB ℱ hBa hind (intervalInputInClosure ℱ P (Finsupp.single q 1))
  rw [itoTerminalIsometry_on_elementary]
  have hc := (predictable_brownian_step_memLp_two hB ℱ q.start q.stop q.coefficient
    q.measurable q.squareIntegrable (hind q.start q.stop q.ordered)).coeFn_toLp
  simpa only [predictableIntervalIntegralLp, q, one_mul] using hc.symm

/-- Every supplied admissible data path has the actual constructed classical
reflection, including continuous increasing pushes and their contact measures. -/
theorem additiveReflectedPath_geometry (D : Ω → Reflection.GlobalData) :
    (∀ ω, Continuous (fun t => additiveReflectedPath D t ω)) ∧
    (∀ ω, Continuous (additiveReflectedLower D ω)) ∧
    (∀ ω, Continuous (additiveReflectedUpper D ω)) ∧
    (∀ ω, additiveReflectedLower D ω 0 = 0) ∧
    (∀ ω, additiveReflectedUpper D ω 0 = 0) ∧
    (∀ ω t, additiveReflectedPath D t ω = (D ω).input t +
      additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
    (∀ ω t, (D ω).lower t ≤ additiveReflectedPath D t ω) ∧
    (∀ ω t, additiveReflectedPath D t ω ≤ (D ω).upper t) ∧
    (∀ ω, (additiveReflectedLower D ω).measure
      {t | (D ω).lower t < additiveReflectedPath D t ω} = 0) ∧
    (∀ ω, (additiveReflectedUpper D ω).measure
      {t | additiveReflectedPath D t ω < (D ω).upper t} = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ω => (Reflection.globalMap (D ω)).continuous
  · exact fun ω => (Reflection.globalSolution (D ω)).continuous_lower
  · exact fun ω => (Reflection.globalSolution (D ω)).continuous_upper
  · exact fun ω => (Reflection.globalSolution (D ω)).lower_zero
  · exact fun ω => (Reflection.globalSolution (D ω)).upper_zero
  · exact fun ω t => (Reflection.globalSolution (D ω)).decomposition t
  · exact fun ω t => (Reflection.globalSolution (D ω)).lower_bound t
  · exact fun ω t => (Reflection.globalSolution (D ω)).upper_bound t
  · exact fun ω => (Reflection.globalSolution (D ω)).lower_contact
  · exact fun ω => (Reflection.globalSolution (D ω)).upper_contact

/-- The actual constructed reflected path supplies the continuous adapted
finite-variation Itô data for unit diffusion and zero ordinary drift. Exact
all-omega Brownian increment representation of the supplied input is required. -/
theorem additiveReflectedPath_itoData {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (D : Ω → Reflection.GlobalData)
    (hz : Adapted ℱ (fun t ω => (D ω).input t))
    (hl : Adapted ℱ (fun t ω => (D ω).lower t))
    (hu : Adapted ℱ (fun t ω => (D ω).upper t))
    (hinput : ∀ ω t, (D ω).input t - (D ω).input 0 = B t ω - B 0 ω) :
    StronglyAdapted ℱ (additiveReflectedPath D) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => additiveReflectedPath D t ω)) ∧
    (∀ᵐ ω ∂P, Continuous (additiveReflectedLower D ω)) ∧
    (∀ᵐ ω ∂P, Continuous (additiveReflectedUpper D ω)) ∧
    (∀ᵐ ω ∂P, additiveReflectedLower D ω 0 = 0) ∧
    (∀ᵐ ω ∂P, additiveReflectedUpper D ω 0 = 0) ∧
    StronglyAdapted ℱ (fun t ω => additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
    ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => (1 : ℝ)) T ∧
        (fun ω => additiveReflectedPath D T ω - additiveReflectedPath D 0 ω -
          (∫ r in Ioc (0 : ℝ) (T : ℝ), (0 : ℝ)) -
          (additiveReflectedLower D ω T - additiveReflectedUpper D ω T)) =ᵐ[P]
            itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  have hg := additiveReflectedPath_geometry D
  refine ⟨(Reflection.adapted_globalMap ℱ D hz hl hu).stronglyAdapted,
    Filter.Eventually.of_forall hg.1,
    Filter.Eventually.of_forall hg.2.1,
    Filter.Eventually.of_forall hg.2.2.1,
    Filter.Eventually.of_forall hg.2.2.2.1,
    Filter.Eventually.of_forall hg.2.2.2.2.1,
    (Reflection.adapted_globalRegulatorNet ℱ D hz hl hu).stronglyAdapted, ?_⟩
  intro T
  obtain ⟨H, hH, hI⟩ := canonical_brownian_increment hB.toIsPreBrownianReal ℱ hBa hind T
  refine ⟨H, hH, ?_⟩
  filter_upwards [hI] with ω hIω
  have h0 := (Reflection.globalSolution (D ω)).path_zero
  have ht := (Reflection.globalSolution (D ω)).decomposition T
  change (Reflection.globalSolution (D ω)).path T -
    (Reflection.globalSolution (D ω)).path 0 - _ -
      ((Reflection.globalSolution (D ω)).lowerPush T -
        (Reflection.globalSolution (D ω)).upperPush T) = _
  rw [h0, ht]
  simp only [integral_zero, sub_zero]
  linarith only [hinput ω T, hIω]

end InterlacingDiffusions.Stochastic
