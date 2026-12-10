module

public import MatrixBougerol.CanonicalItoTimeShiftDensity

/-! Deterministic shifts of actual bounded continuous Itô integrals, derived
from translated predictable inputs and terminal isometry continuity. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.CanonicalItoTimeShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma bounded_terminal_timeShift (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C:ℝ)) (s T : ℝ≥0) :
    itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (continuousAdaptedInput ℱ K hKa hKc C (s+T) hKb -
        continuousAdaptedInput ℱ K hKa hKc C s hKb) =
    itoTerminalIsometry (shiftedBrownian_isBrownian hB s).toIsPreBrownianReal
      (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
      (shiftedBrownian_increment_indep ℱ B hind s)
      (continuousAdaptedInput (shiftedFiltration ℱ s) (shiftedIntegrand K s)
        (shiftedIntegrand_adapted ℱ K hKa s) (shiftedIntegrand_continuous K hKc s) C T
        (hKb.mono fun _ h t => h (s+t))) := by
  let h2 := boundedAdapted_memLp_two ℱ K hKa C hKb
  let hs2 := boundedAdapted_memLp_two (shiftedFiltration ℱ s) (shiftedIntegrand K s)
    (shiftedIntegrand_adapted ℱ K hKa s) C (hKb.mono fun _ h t => h (s+t))
  let x := fun n => predictableStepCombination (shiftedFiltration ℱ s) (shiftedIntegrand K s)
    (shiftedIntegrand_adapted ℱ K hKa s) hs2 T n
  have he (n : ℕ) : itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (intervalInputInClosure ℱ P (translatedSteps ℱ K hKa h2 s T n)) =
      itoTerminalIsometry (shiftedBrownian_isBrownian hB s).toIsPreBrownianReal
        (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
        (shiftedBrownian_increment_indep ℱ B hind s)
        (intervalInputInClosure (shiftedFiltration ℱ s) P (x n)) :=
    Lp.ext (translated_terminal_finite hB ℱ hBa hind s (x n))
  have hleft := itoTerminalIsometry_tendsto hB.toIsPreBrownianReal ℱ hBa hind atTop _ _
    (translatedSteps_tendsto ℱ K hKa hKc C hKb s T)
  have hright := itoTerminalIsometry_tendsto (shiftedBrownian_isBrownian hB s).toIsPreBrownianReal
    (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
    (shiftedBrownian_increment_indep ℱ B hind s) atTop _ _
    (continuousAdaptedInput_steps_tendsto (shiftedFiltration ℱ s) (shiftedIntegrand K s)
      (shiftedIntegrand_adapted ℱ K hKa s) (shiftedIntegrand_continuous K hKc s) C T
      (hKb.mono fun _ h t => h (s+t)))
  exact tendsto_nhds_unique hleft (hright.congr fun n => (he n).symm)

lemma continuousLocalIto_eq_bounded_terminal (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C:ℝ)) (T : ℝ≥0) :
    continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P]
      itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
        (continuousAdaptedInput ℱ K hKa hKc C T hKb) := by
  have h := continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc T
    (horizonIntegrand_memLp_two ℱ K hKa hKc C T hKb)
  have he : continuousPredictableL2Input ℱ K hKa hKc T
      (horizonIntegrand_memLp_two ℱ K hKa hKc C T hKb) =
      continuousAdaptedInput ℱ K hKa hKc C T hKb := by
    apply Subtype.ext
    apply Lp.ext
    exact (continuousPredictableL2Input_coeFn ℱ K hKa hKc T _).trans
      (continuousAdaptedInput_coeFn ℱ K hKa hKc C T hKb).symm
  rwa [he] at h

lemma bounded_continuousLocalIto_timeShift_fixed (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C:ℝ)) (s T : ℝ≥0) :
    (fun ω => continuousLocalIto hB ℱ hBa hind K hKa hKc (s+T) ω -
      continuousLocalIto hB ℱ hBa hind K hKa hKc s ω) =ᵐ[P]
      continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
        (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
        (shiftedIntegrand_continuous K hKc s) T := by
  have he := bounded_terminal_timeShift hB ℱ hBa hind K hKa hKc C hKb s T
  rw [map_sub] at he
  have hsub := Lp.coeFn_sub
    (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (continuousAdaptedInput ℱ K hKa hKc C (s+T) hKb))
    (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (continuousAdaptedInput ℱ K hKa hKc C s hKb))
  rw [he] at hsub
  filter_upwards [continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind K hKa hKc C hKb (s+T),
    continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind K hKa hKc C hKb s,
    continuousLocalIto_eq_bounded_terminal (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
      (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
      (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
      (shiftedIntegrand_continuous K hKc s) C (hKb.mono fun _ h t => h (s+t)) T,
    hsub] with ω htop hbase hshift hsum
  exact (congrArg₂ (·-·) htop hbase).trans (hsum.symm.trans hshift.symm)



theorem bounded_continuousLocalIto_timeShift (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C:ℝ)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc (s+t) ω -
      continuousLocalIto hB ℱ hBa hind K hKa hKc s ω =
      continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
        (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
        (shiftedIntegrand_continuous K hKc s) t ω := by
  have hc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hsc := (continuousLocalIto_spec (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
    (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
    (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
    (shiftedIntegrand_continuous K hKc s)).2.1
  exact continuous_process_indistinguishable _ _
    (hc.mono fun ω h => (h.comp (continuous_const.add continuous_id)).sub continuous_const) hsc
    (fun t => bounded_continuousLocalIto_timeShift_fixed hB ℱ hBa hind K hKa hKc C hKb s t)

end MatrixBougerol.CanonicalItoTimeShift
