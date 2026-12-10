module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAEContinuousIto
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime
public import Mathlib.MeasureTheory.Measure.Prod

/-! Bounded continuous state cutoffs killed at the actual constructed lifetime
are adapted and continuous at product-almost-every time/sample point. Hence
the preceding genuine Brownian integral bridge applies without assuming
endpoint convergence. Prefix locality and endpoint trace are separate edges. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Zero after the actual interior lifetime, including at the lifetime. -/
def scalarLifetimeCutoff {Ω : Type*} (τ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (H : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) < τ ω then H (X t ω) else 0

theorem scalarLifetimeCutoff_continuousAt {Ω : Type*}
    (τ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (H : ℝ → ℝ) (hH : Continuous H)
    (ω : Ω) (t : ℝ≥0) (hne : (t : WithTop ℝ≥0) ≠ τ ω)
    (hc : (t : WithTop ℝ≥0) < τ ω → ContinuousAt (fun s => X s ω) t) :
    ContinuousAt (fun s => scalarLifetimeCutoff τ X H s ω) t := by
  by_cases ht : (t : WithTop ℝ≥0) < τ ω
  · have he : (fun s => scalarLifetimeCutoff τ X H s ω) =ᶠ[𝓝 t]
        (fun s => H (X s ω)) := by
      filter_upwards [WithTop.continuous_coe.continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds ht)] with s hs
      exact if_pos hs
    exact (hH.continuousAt.comp (hc ht)).congr_of_eventuallyEq he
  · have hgt : τ ω < (t : WithTop ℝ≥0) := lt_of_le_of_ne (le_of_not_gt ht) hne.symm
    have he : (fun s => scalarLifetimeCutoff τ X H s ω) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [WithTop.continuous_coe.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hgt)] with s hs
      exact if_neg (not_lt_of_ge hs.le)
    exact continuousAt_const.congr_of_eventuallyEq he

theorem scalar_positiveClock_ne_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [SFinite P] (τ : Ω → WithTop ℝ≥0) (hm : Measurable τ)
    (hpos : ∀ ω, 0 < τ ω) :
    ∀ᵐ z : ℝ × Ω ∂volume.prod P, (z.1.toNNReal : WithTop ℝ≥0) ≠ τ z.2 := by
  have hg : Measurable (fun ω => (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp (hm.untopD 0)
  have he : MeasurableSet {z : ℝ × Ω | z.1 ≠ (((τ z.2).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)} :=
    (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)).compl
  have hae : ∀ᵐ z : ℝ × Ω ∂volume.prod P, z.1 ≠ (((τ z.2).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) := by
    apply (Measure.ae_prod_iff_ae_ae he).mpr
    apply (Measure.ae_ae_comm he).mpr
    exact Eventually.of_forall fun ω => (volume : Measure ℝ).ae_ne
      (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  filter_upwards [hae] with z hz hze
  have hp : 0 < z.1.toNNReal := WithTop.coe_lt_coe.mp (by simpa only [←hze, WithTop.coe_zero] using hpos z.2)
  have hr : 0 < z.1 := Real.toNNReal_pos.mp hp
  apply hz
  rw [←hze,WithTop.untopD_coe,Real.coe_toNNReal _ hr.le]

namespace ScalarInteriorFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem lifetimeCutoff_adapted (H : ℝ → ℝ) (hH : Continuous H) :
    StronglyAdapted ℱ (scalarLifetimeCutoff F.lifetime F.path H) := by
  intro t
  have hs : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < F.lifetime ω} := by
    simpa only [compl_ofPred,not_le] using (F.lifetime_isStoppingTime t).compl
  exact StronglyMeasurable.ite hs
    (hH.comp_stronglyMeasurable (F.path_adapted t)) stronglyMeasurable_const

theorem lifetimeCutoff_product_ae_continuousAt (H : ℝ → ℝ) (hH : Continuous H) :
    ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      ContinuousAt (fun t => scalarLifetimeCutoff F.lifetime F.path H t z.2) z.1.toNNReal := by
  have hne := scalar_positiveClock_ne_ae P F.lifetime F.lifetime_isStoppingTime.measurable' F.lifetime_pos
  have hpc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae
    F.path_continuousAt_before_lifetime
  filter_upwards [hne,hpc] with z hn hc
  exact scalarLifetimeCutoff_continuousAt F.lifetime F.path H hH z.2 z.1.toNNReal hn
    (hc z.1.toNNReal)

theorem lifetimeCutoff_bound (H : ℝ → ℝ) (C : ℝ≥0) (hH : ∀ y, ‖H y‖ ≤ (C : ℝ)) :
    ∀ ω t, ‖scalarLifetimeCutoff F.lifetime F.path H t ω‖ ≤ (C : ℝ) := by
  intro ω t
  unfold scalarLifetimeCutoff
  split_ifs
  · exact hH _
  · simpa only [norm_zero] using C.coe_nonneg

/-- Actual continuous true Brownian martingale for a bounded state cutoff,
including through every fixed horizon beyond a possible finite lifetime. -/
theorem exists_lifetimeCutoff_ito (H : ℝ → ℝ) (hH : Continuous H) (C : ℝ≥0)
    (hHb : ∀ y, ‖H y‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    ∃ M : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      ∀ t, t ≤ T → ∃ G : predictableL2Closure ℱ P,
        (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (scalarLifetimeCutoff F.lifetime F.path H) t ∧
        M t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G :=
  exists_scalar_aeContinuous_ito_on_horizon hB ℱ hBa hind _
    (F.lifetimeCutoff_adapted H hH) (F.lifetimeCutoff_product_ae_continuousAt H hH)
    C T (Eventually.of_forall (F.lifetimeCutoff_bound H C hHb))

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
