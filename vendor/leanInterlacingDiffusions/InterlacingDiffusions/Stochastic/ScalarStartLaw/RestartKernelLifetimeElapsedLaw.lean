module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeElapsed
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The exact finite-measure identity of the lifetime-killed observation at
a stopped-measurable elapsed time. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

private theorem measurable_lifetime_observation (x : I) (v : Ω → ℝ≥0) (hv : Measurable v) :
    Measurable (fun ω => (F.interior x).path (v ω) ω) := by
  have hJoint : Measurable (fun p : ℝ≥0 × Ω => (F.interior x).path p.1 p.2) :=
    (F.interior x).path_joint_measurable
  have hm : Measurable (fun ω => (v ω,ω)) := hv.prodMk measurable_id
  change Measurable ((fun p : ℝ≥0 × Ω => (F.interior x).path p.1 p.2) ∘ fun ω => (v ω,ω))
  exact hJoint.comp hm

/-- The actual killed observation after a finite stopping time and a
stopped-measurable elapsed time has the mixture of the actual killed laws
with the joint surviving state and elapsed time as its input. -/
theorem restart_of_finite_stoppingTime_elapsed
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (q : Ω → ℝ≥0) (hq : Measurable[hr.measurableSpace] q)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    let X := F.interior x
    Measure.map (fun ω => X.path (r ω+q ω) ω) (P.restrict (A ∩
      {ω | ((r ω+q ω : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (fun ω => (X.path (r ω) ω,q ω)) (P.restrict (A ∩
        {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}))).bind (F.realStartKernel R) := by
  let X := F.interior x
  let rt := fun ω => r ω+q ω
  let Y := fun ω => X.path (rt ω) ω
  let Z := fun ω => (X.path (r ω) ω,q ω)
  let D := A ∩ {ω | (rt ω : WithTop ℝ≥0) < X.lifetime ω}
  let U := A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}
  let ν := Measure.map Z (P.restrict U)
  let : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let K := F.realStartKernel R
  let L : Kernel Unit (ℝ × ℝ≥0) := Kernel.const Unit ν
  let : IsFiniteKernel K := ⟨⟨1,ENNReal.one_lt_top,F.realStartKernel_mass_le_one R⟩⟩
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hqm : Measurable q := hq.mono hr.measurableSpace_le le_rfl
  have hrt : Measurable rt := hrm.add hqm
  have hY : Measurable Y := F.measurable_lifetime_observation x rt hrt
  have hZ : Measurable Z := (F.measurable_lifetime_observation x r hrm).prodMk hqm
  change Measure.map Y (P.restrict D) = (K ∘ₖ L) ()
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hgi : Integrable (fun y => g y) ((K ∘ₖ L) ()) := (integrable_const ‖g‖).mono'
    g.continuous.measurable.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)
  have hgK : StronglyMeasurable (fun p => ∫ y, g y ∂K p) :=
    g.continuous.measurable.stronglyMeasurable.integral_kernel
  calc
    _ = ∫ ω in D, g (Y ω) ∂P := integral_map hY.aemeasurable g.continuous.aestronglyMeasurable
    _ = ∫ ω in U, (∫ y, g y ∂K (Z ω)) ∂P :=
      F.integral_restart_of_finite_stoppingTime_elapsed R hNull x hr q hq hA g
    _ = ∫ p, (∫ y, g y ∂K p) ∂ν := (integral_map hZ.aemeasurable hgK.aestronglyMeasurable).symm
    _ = _ := (Kernel.integral_comp (κ := L) (η := K) (a := ()) hgi).symm

/-- The exact random-elapsed restart identity can be tested by any bounded
measurable signed function. No continuity of the test is needed. -/
theorem integral_restart_of_finite_stoppingTime_elapsed_bounded
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (q : Ω → ℝ≥0) (hq : Measurable[hr.measurableSpace] q)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    let X := F.interior x
    (∫ ω in A ∩ {ω | ((r ω+q ω : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω},
      g (X.path (r ω+q ω) ω) ∂P) =
      ∫ ω in A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω},
        (∫ y, g y ∂F.realStartKernel R (X.path (r ω) ω,q ω)) ∂P := by
  let X := F.interior x
  let rt := fun ω => r ω+q ω
  let Y := fun ω => X.path (rt ω) ω
  let Z := fun ω => (X.path (r ω) ω,q ω)
  let D := A ∩ {ω | (rt ω : WithTop ℝ≥0) < X.lifetime ω}
  let U := A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}
  let ν := Measure.map Z (P.restrict U)
  let : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let K := F.realStartKernel R
  let : IsFiniteKernel K := ⟨⟨1,ENNReal.one_lt_top,F.realStartKernel_mass_le_one R⟩⟩
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hqm : Measurable q := hq.mono hr.measurableSpace_le le_rfl
  have hrt : Measurable rt := hrm.add hqm
  have hY : Measurable Y := F.measurable_lifetime_observation x rt hrt
  have hZ : Measurable Z := (F.measurable_lifetime_observation x r hrm).prodMk hqm
  have hLaw := F.restart_of_finite_stoppingTime_elapsed R hNull x hr q hq hA
  change Measure.map Y (P.restrict D) = ν.bind K at hLaw
  have hTest : StronglyMeasurable (fun p => ∫ y, g y ∂K p) := hg.stronglyMeasurable.integral_kernel
  calc
    _ = ∫ y, g y ∂Measure.map Y (P.restrict D) := (integral_map hY.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂ν.bind K := by rw [hLaw]
    _ = ∫ p, (∫ y, g y ∂K p) ∂ν := integral_bind_finiteKernel_bounded ν K g hg C hC
    _ = _ := integral_map hZ.aemeasurable hTest.aestronglyMeasurable

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
