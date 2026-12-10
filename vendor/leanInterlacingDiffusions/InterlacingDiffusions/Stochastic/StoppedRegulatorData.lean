module
public import InterlacingDiffusions.Stochastic.AdditiveReflectedProcess
public import InterlacingDiffusions.Reflection.Stopped
public import InterlacingDiffusions.Reflection.RegulatorSign
public import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic
/-! Freeze the actual pushing functions at a finite stopping time and keep the
supplied additive input running. This continuation equals classical reflection
on the cutoff prefix. Contacts hold for the actual stopped measures; no wall
bound or reflection assertion after the cutoff, noise stopping, or killing
endpoint extension is asserted. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic
variable {Ω : Type*}

/-- Freeze the actual constructed lower pushing function. -/
def stoppedRegulatorLower (D : Ω → Reflection.GlobalData) (ρ : Ω → ℝ≥0) :
    Ω → StieltjesFunction ℝ≥0 :=
  fun ω => Reflection.stoppedStieltjes (additiveReflectedLower D ω) (ρ ω)

/-- Freeze the actual constructed upper pushing function. -/
def stoppedRegulatorUpper (D : Ω → Reflection.GlobalData) (ρ : Ω → ℝ≥0) :
    Ω → StieltjesFunction ℝ≥0 :=
  fun ω => Reflection.stoppedStieltjes (additiveReflectedUpper D ω) (ρ ω)

/-- The actual regulator net evaluated on the random cutoff prefix. -/
def stoppedRegulatorNet (D : Ω → Reflection.GlobalData) (ρ : Ω → ℝ≥0) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => additiveReflectedLower D ω (min t (ρ ω)) -
    additiveReflectedUpper D ω (min t (ρ ω))

/-- Keep the supplied input running while freezing only the regulators. -/
def stoppedRegulatorContinuation (D : Ω → Reflection.GlobalData) (ρ : Ω → ℝ≥0) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => (D ω).input t + stoppedRegulatorNet D ρ t ω


theorem stoppedRegulatorData_geometry (D : Ω → Reflection.GlobalData) (ρ : Ω → ℝ≥0) :
    (∀ ω, Continuous (fun t => stoppedRegulatorNet D ρ t ω)) ∧
    (∀ ω, Continuous (fun t => stoppedRegulatorContinuation D ρ t ω)) ∧
    (∀ ω, Continuous (stoppedRegulatorLower D ρ ω)) ∧
    (∀ ω, Continuous (stoppedRegulatorUpper D ρ ω)) ∧
    (∀ ω, stoppedRegulatorLower D ρ ω 0 = 0) ∧
    (∀ ω, stoppedRegulatorUpper D ρ ω 0 = 0) ∧
    (∀ ω t, stoppedRegulatorNet D ρ t ω =
      stoppedRegulatorLower D ρ ω t - stoppedRegulatorUpper D ρ ω t) ∧
    (∀ ω t, t ≤ ρ ω → stoppedRegulatorContinuation D ρ t ω = additiveReflectedPath D t ω) ∧
    (∀ ω, (stoppedRegulatorLower D ρ ω).measure (Ioi (ρ ω)) = 0) ∧
    (∀ ω, (stoppedRegulatorUpper D ρ ω).measure (Ioi (ρ ω)) = 0) ∧
    (∀ ω, ∀ᵐ t ∂(stoppedRegulatorLower D ρ ω).measure,
      stoppedRegulatorContinuation D ρ t ω = (D ω).lower t) ∧
    (∀ ω, ∀ᵐ t ∂(stoppedRegulatorUpper D ρ ω).measure,
      stoppedRegulatorContinuation D ρ t ω = (D ω).upper t) := by
  have hnet (ω) : Continuous (fun t => stoppedRegulatorNet D ρ t ω) :=
    (((Reflection.globalSolution (D ω)).continuous_lower).comp
      (continuous_id.min continuous_const)).sub
      (((Reflection.globalSolution (D ω)).continuous_upper).comp
        (continuous_id.min continuous_const))
  have hprefix (ω t) (ht : t ≤ ρ ω) :
      stoppedRegulatorContinuation D ρ t ω = additiveReflectedPath D t ω := by
    change (D ω).input t +
      ((Reflection.globalSolution (D ω)).lowerPush (min t (ρ ω)) -
        (Reflection.globalSolution (D ω)).upperPush (min t (ρ ω))) =
      (Reflection.globalSolution (D ω)).path t
    rw [min_eq_left ht, (Reflection.globalSolution (D ω)).decomposition t]
    ring
  refine ⟨hnet, fun ω => (D ω).input.continuous.add (hnet ω),
    fun ω => Reflection.continuous_stoppedStieltjes _
      (Reflection.globalSolution (D ω)).continuous_lower _,
    fun ω => Reflection.continuous_stoppedStieltjes _
      (Reflection.globalSolution (D ω)).continuous_upper _,
    ?_, ?_, fun _ _ => rfl, hprefix, ?_, ?_, ?_, ?_⟩
  · intro ω
    simpa only [stoppedRegulatorLower, Reflection.stoppedStieltjes_apply, min_eq_left (show 0 ≤ ρ ω from zero_le), additiveReflectedLower] 
      using (Reflection.globalSolution (D ω)).lower_zero
  · intro ω
    simpa only [stoppedRegulatorUpper, Reflection.stoppedStieltjes_apply, min_eq_left (show 0 ≤ ρ ω from zero_le), additiveReflectedUpper] 
      using (Reflection.globalSolution (D ω)).upper_zero
  · intro ω
    rw [stoppedRegulatorLower, Reflection.stoppedStieltjes_measure,
      Measure.restrict_apply measurableSet_Ioi]
    simp only [Ioi_inter_Iic, Ioc_self, measure_empty]
  · intro ω
    rw [stoppedRegulatorUpper, Reflection.stoppedStieltjes_measure,
      Measure.restrict_apply measurableSet_Ioi]
    simp only [Ioi_inter_Iic, Ioc_self, measure_empty]
  · intro ω
    rw [stoppedRegulatorLower, Reflection.stoppedStieltjes_measure]
    apply (ae_restrict_iff' measurableSet_Iic).mpr
    filter_upwards [(Reflection.globalSolution (D ω)).ae_lower_contact] with t ht htle
    rw [hprefix ω t htle]
    exact ht
  · intro ω
    rw [stoppedRegulatorUpper, Reflection.stoppedStieltjes_measure]
    apply (ae_restrict_iff' measurableSet_Iic).mpr
    filter_upwards [(Reflection.globalSolution (D ω)).ae_upper_contact] with t ht htle
    rw [hprefix ω t htle]
    exact ht

theorem stoppedRegulatorData_stronglyAdapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (D : Ω → Reflection.GlobalData)
    (hz : Adapted ℱ (fun t ω => (D ω).input t))
    (hl : Adapted ℱ (fun t ω => (D ω).lower t))
    (hu : Adapted ℱ (fun t ω => (D ω).upper t))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    StronglyAdapted ℱ (stoppedRegulatorNet D ρ) ∧
    StronglyAdapted ℱ (stoppedRegulatorContinuation D ρ) := by
  let R : ℝ≥0 → Ω → ℝ := fun t ω =>
    (Reflection.globalSolution (D ω)).lowerPush t -
      (Reflection.globalSolution (D ω)).upperPush t
  have hRa : StronglyAdapted ℱ R :=
    (Reflection.adapted_globalRegulatorNet ℱ D hz hl hu).stronglyAdapted
  have hRc : ∀ ω, Continuous (fun t => R t ω) := fun ω =>
    (Reflection.globalSolution (D ω)).continuous_lower.sub
      (Reflection.globalSolution (D ω)).continuous_upper
  have heq : stoppedProcess R (fun ω => (ρ ω : WithTop ℝ≥0)) =
      stoppedRegulatorNet D ρ := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  have hstop := hRa.stoppedProcess hRc hρ
  rw [heq] at hstop
  exact ⟨hstop, hz.stronglyAdapted.add hstop⟩

theorem stoppedRegulatorData_itoData {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (D : Ω → Reflection.GlobalData)
    (hz : Adapted ℱ (fun t ω => (D ω).input t))
    (hl : Adapted ℱ (fun t ω => (D ω).lower t))
    (hu : Adapted ℱ (fun t ω => (D ω).upper t))
    (hinput : ∀ ω t, (D ω).input t - (D ω).input 0 = B t ω - B 0 ω)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) :
    StronglyAdapted ℱ (stoppedRegulatorContinuation D ρ) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => stoppedRegulatorContinuation D ρ t ω)) ∧
    (∀ᵐ ω ∂P, Continuous (stoppedRegulatorLower D ρ ω)) ∧
    (∀ᵐ ω ∂P, Continuous (stoppedRegulatorUpper D ρ ω)) ∧
    (∀ᵐ ω ∂P, stoppedRegulatorLower D ρ ω 0 = 0) ∧
    (∀ᵐ ω ∂P, stoppedRegulatorUpper D ρ ω 0 = 0) ∧
    StronglyAdapted ℱ (fun t ω => stoppedRegulatorLower D ρ ω t - stoppedRegulatorUpper D ρ ω t) ∧
    ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => (1 : ℝ)) T ∧
        (fun ω => stoppedRegulatorContinuation D ρ T ω - stoppedRegulatorContinuation D ρ 0 ω -
          (∫ _r in Ioc (0 : ℝ) (T : ℝ), (0 : ℝ)) -
          (stoppedRegulatorLower D ρ ω T - stoppedRegulatorUpper D ρ ω T)) =ᵐ[P]
            itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  obtain ⟨hnet, hX, hL, hU, hL0, hU0, hneteq, hprefix, hsL, hsU, hcL, hcU⟩ :=
    stoppedRegulatorData_geometry D ρ
  obtain ⟨hRa, hXa⟩ := stoppedRegulatorData_stronglyAdapted ℱ D hz hl hu ρ hρ
  refine ⟨hXa, Filter.Eventually.of_forall hX, Filter.Eventually.of_forall hL,
    Filter.Eventually.of_forall hU, Filter.Eventually.of_forall hL0,
    Filter.Eventually.of_forall hU0, hRa, ?_⟩
  intro T
  obtain ⟨H, hH, hI⟩ := canonical_brownian_increment hB.toIsPreBrownianReal ℱ hBa hind T
  refine ⟨H, hH, ?_⟩
  filter_upwards [hI] with ω hIω
  have hz0 : stoppedRegulatorNet D ρ 0 ω = 0 := by rw [hneteq, hL0, hU0, sub_self]
  change (D ω).input T + stoppedRegulatorNet D ρ T ω -
    ((D ω).input 0 + stoppedRegulatorNet D ρ 0 ω) - _ -
      (stoppedRegulatorLower D ρ ω T - stoppedRegulatorUpper D ρ ω T) = _
  rw [hz0, ← hneteq ω T]
  simp only [integral_zero, sub_zero, add_zero]
  linarith only [hinput ω T, hIω]

/-- The stopped pushing measures see only prefix times, so other wall processes
agreeing on that prefix have the same actual contact identities. -/
theorem stoppedRegulatorData_contact_of_prefix_walls {Ω : Type*} (D : Ω → Reflection.GlobalData) (ρ : Ω → ℝ≥0)
    (l r : ℝ≥0 → Ω → ℝ)
    (hl : ∀ ω t, t ≤ ρ ω → (D ω).lower t = l t ω)
    (hu : ∀ ω t, t ≤ ρ ω → (D ω).upper t = r t ω) :
    (∀ ω, ∀ᵐ t ∂(stoppedRegulatorLower D ρ ω).measure,
      stoppedRegulatorContinuation D ρ t ω = l t ω) ∧
    (∀ ω, ∀ᵐ t ∂(stoppedRegulatorUpper D ρ ω).measure,
      stoppedRegulatorContinuation D ρ t ω = r t ω) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcL, hcU⟩ := stoppedRegulatorData_geometry D ρ
  have hleL (ω) : ∀ᵐ t ∂(stoppedRegulatorLower D ρ ω).measure, t ≤ ρ ω := by
    rw [stoppedRegulatorLower, Reflection.stoppedStieltjes_measure]
    exact ae_restrict_mem measurableSet_Iic
  have hleU (ω) : ∀ᵐ t ∂(stoppedRegulatorUpper D ρ ω).measure, t ≤ ρ ω := by
    rw [stoppedRegulatorUpper, Reflection.stoppedStieltjes_measure]
    exact ae_restrict_mem measurableSet_Iic
  constructor
  · intro ω
    filter_upwards [hcL ω, hleL ω] with t ht hle
    exact ht.trans (hl ω t hle)
  · intro ω
    filter_upwards [hcU ω, hleU ω] with t ht hle
    exact ht.trans (hu ω t hle)

end InterlacingDiffusions.Stochastic
