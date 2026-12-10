module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactRestartLaw
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Deterministic restart and Chapman–Kolmogorov for the actual scalar
interior-lifetime killed law, with a transition kernel on the live state space. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The actual lifetime-killed future law on every event measurable at the
deterministic restart time. -/
theorem restart_of_regular
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let X := F.interior x
    Measure.map (X.path (s+t)) (P.restrict (A ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (X.path s) (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel R (y,t)) :=
  F.restart_of_compact R (fun n z r q hst _ hD =>
    (F.stages n).restart_of_regular R (E.inside n) hnull z r q hst hD) x s t hA

/-- At a finite stopping time, on every event in the stopped filtration,
the actual lifetime-killed future restarts from the actual surviving state. -/
theorem restart_of_finite_stoppingTime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    let X := F.interior x
    Measure.map (fun ω => X.path (r ω+t) ω) (P.restrict (A ∩
      {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (fun ω => X.path (r ω) ω) (P.restrict (A ∩
        {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel R (y,t)) :=
  F.restart_of_compact_at_finite_stoppingTime R x hr t (fun n z _ hD hcap =>
    (F.stages n).restart_of_finite_stoppingTime R (E.inside n) hNull z hr t hD hcap) hA

/-- Chapman–Kolmogorov for the actual killed laws on the ambient real line. -/
theorem chapman_kolmogorov
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) (s t : ℝ≥0) :
    F.kernel R (x,s+t) = (F.kernel R (x,s)).bind (fun y => F.realStartKernel R (y,t)) := by
  simpa only [kernel_apply, ScalarInteriorFamily.killedLaw, univ_inter] using
    F.restart_of_regular R hnull x s t (A := univ) MeasurableSet.univ

/-- The actual killed transition kernel on the open live state space. -/
def interiorTransition (t : ℝ≥0) : Kernel I I :=
  ((F.kernel R).comap (fun x => (x,t)) (measurable_id.prodMk measurable_const)).comapRight
    (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet)

/-- Returning the live-subtype law to the ambient line recovers the full
actual killed law. -/
theorem interiorTransition_map (x : I) (t : ℝ≥0) :
    ((F.interiorTransition R t) x).map (Subtype.val : I → ℝ) = F.kernel R (x,t) := by
  rw [interiorTransition, Kernel.comapRight_apply, Kernel.comap_apply,
    map_comap_subtype_coe R.isOpen.measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact F.kernel_compl_eq_zero R x t

/-- The actual interior transition loses mass only through killing. -/
theorem interiorTransition_mass_le_one (t : ℝ≥0) (x : I) :
    F.interiorTransition R t x univ ≤ 1 := by
  have h := congrArg (fun m : Measure ℝ => m univ) (F.interiorTransition_map R x t)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
  exact h.trans_le (F.kernel_mass_le_one R (x,t))

/-- The time-zero interior transition is the identity kernel. -/
theorem interiorTransition_zero : F.interiorTransition R 0 = Kernel.id := by
  ext1 x
  apply (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).map_injective
  rw [F.interiorTransition_map R, F.kernel_zero R, Kernel.id_apply, Measure.map_dirac' measurable_subtype_coe x]

/-- Composition of the actual live-state subprobability kernels, in time
order, is the transition over the summed time. -/
theorem interiorTransition_add
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (s t : ℝ≥0) : F.interiorTransition R (s+t) =
      F.interiorTransition R t ∘ₖ F.interiorTransition R s := by
  ext1 x
  apply (MeasurableEmbedding.subtype_coe R.isOpen.measurableSet).map_injective
  have hκ : Measurable (fun y : ℝ => F.realStartKernel R (y,t)) :=
    (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
  rw [F.interiorTransition_map R, Kernel.comp_apply,
    Measure.map_bind (F.interiorTransition R t).measurable.aemeasurable
      measurable_subtype_coe.aemeasurable,
    F.chapman_kolmogorov R hnull, ← F.interiorTransition_map R x s,
    Measure.bind_map measurable_subtype_coe.aemeasurable hκ.aemeasurable]
  simp_rw [F.interiorTransition_map R]
  congr 1
  funext y
  exact extendStartKernel_apply_of_mem R.isOpen.measurableSet (F.kernel R)
    (y.val,t) y.property

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
