module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedStoppedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedCoalescingInterface

/-! Instantiate the coalescing restart contract for genuine compact
conservative absorption, retaining the actual atoms. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ)
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)
  (l u : ℝ)

/-- The full marginal of the actual absorbed path, including its endpoint
probabilities. Any given driver yields the same law. -/
def globalScalarAbsorbedFullLaw (i : ι) (t : ℝ≥0) (x : ℝ) : Measure ℝ :=
  Measure.map (globalScalarAbsorbedPath hσ Z l u i x t) P

instance globalScalarAbsorbedFullLaw_probability (i : ι) (t : ℝ≥0) (x : ℝ) :
    IsProbabilityMeasure (globalScalarAbsorbedFullLaw hσ Z l u i t x) := by
  unfold globalScalarAbsorbedFullLaw
  infer_instance

theorem globalScalarAbsorbedFullLaw_zero (i : ι) (x : ℝ) :
    globalScalarAbsorbedFullLaw hσ Z l u i 0 x = Measure.dirac x := by
  have he : globalScalarAbsorbedPath hσ Z l u i x 0 = fun _ => x :=
    funext (globalScalarAbsorbedPath_initial hσ Z l u i x)
  rw [globalScalarAbsorbedFullLaw,he,Measure.map_const,measure_univ,one_smul]

/-- In particular both finite endpoints are permanent unit atoms when
used as initial states. -/
theorem globalScalarAbsorbedFullLaw_of_initial_notMem
    (i : ι) (t : ℝ≥0) (x : ℝ) (hx : x ∉ Ioo l u) :
    globalScalarAbsorbedFullLaw hσ Z l u i t x = Measure.dirac x := by
  have he : globalScalarAbsorbedPath hσ Z l u i x t = fun _ => x := by
    funext ω
    change compactAbsorb (Z i x).path l u t ω = x
    rw [compactAbsorb_eq_initial_of_notMem _ _ _ ω
      (by simpa only [(Z i x).initial] using hx) t, (Z i x).initial]
  rw [globalScalarAbsorbedFullLaw,he,Measure.map_const,measure_univ,one_smul]

variable (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))

include hσb

theorem globalScalarAbsorbedFullLaw_eq_of_driver
    (i j : ι) (t : ℝ≥0) (x : ℝ) :
    globalScalarAbsorbedFullLaw hσ Z l u i t x =
      globalScalarAbsorbedFullLaw hσ Z l u j t x := by
  have h := (global_scalar_continuousPath_identDistrib (hσ := hσ) hσb (Z i x) (Z j x)).comp
    ((ContinuousMap.measurable_eval t).comp (measurable_compactAbsorbContinuousPath l u))
  exact h.map_eq

variable (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hPaths hVector hNull

/-- All finite subsets of the actual absorbed driver family supply the
full coalescing restart contract. Inactive labels are already frozen in the
stopped path law. -/
def globalScalarAbsorbedCoalescingRestartFamily (i₀ : ι) :
    ScalarCoalescingRestartFamily (ι := ι) P ℱ
      (globalScalarAbsorbedFullLaw hσ Z l u i₀) where
  path := globalScalarAbsorbedPath hσ Z l u
  adapted := globalScalarAbsorbedPath_stronglyAdapted hσ Z l u
  continuous_path := globalScalarAbsorbedPath_continuous hσ Z l u
  initial := globalScalarAbsorbedPath_initial hσ Z l u
  kernel := fun _ j => globalScalarAbsorbedJointKernel hσ (fun i x => Z (j i) x) l u
  kernel_markov := fun _ _ => inferInstance
  pathLaw := fun _ _ => globalScalarAbsorbedJointKernel_apply hσ _ l u
  terminalLaw := by
    intro n j x t
    exact globalScalarAbsorbedJointKernel_map_eval hσ (fun i x => Z (j i) x) l u hσb
      (hPaths.precomp j.injective) (globalScalarAbsorbedFullLaw hσ Z l u i₀)
      (fun i z s => globalScalarAbsorbedFullLaw_eq_of_driver hσ Z l u hσb (j i) i₀ s z) x t
  stoppedLaw := by
    intro n j x r hr T hCap A hA
    have hV (s t : ℝ≥0) (hst : s ≤ t) :
        Indep (MeasurableSpace.comap (fun ω i => B (j i) t ω - B (j i) s ω)
          inferInstance) (ℱ s) P := by
      apply indep_of_indep_of_le_left (hVector s t hst)
      exact MeasurableSpace.comap_le_comap_of_eq_comp (fun z : ι → ℝ => fun i => z (j i))
        (Measurable.of_eval fun i => measurable_pi_apply (j i)) rfl
    have hr₀ : Measurable[hr.measurableSpace] r := by
      simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        using hr.measurable.untopA
    have hδ : Measurable[hr.measurableSpace] (fun ω => T-r ω) := by
      let : MeasurableSpace Ω := hr.measurableSpace
      exact measurable_const.sub hr₀
    exact globalScalarAbsorbedFuturePath_parameter_law hσ (fun i x => Z (j i) x) l u
      hσb (hPaths.precomp j.injective) hV hNull x hr T (ae_of_all _ hCap) _ hδ hA

end InterlacingDiffusions.Stochastic.ScalarStartLaw
