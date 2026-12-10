module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppingCountable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The terminal isometry controls the error of a literal left sum on
any of the Brownian bases used by stopping-clock approximation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The pointwise square error of the predictable mesh approximation
to the integrand at a fixed horizon. -/
def scalarItoMeshError (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ)
    (z : ℝ × Ω) : ℝ :=
  (predictableStepFunction K T n z - horizonIntegrand K T z)^2

/-- The deterministic amplitude bound gives a fixed product-integrable
dominator for the mesh error, uniformly over processes with this bound. -/
theorem scalarItoMeshError_dominated (K : ℝ≥0 → Ω → ℝ) (C T : ℝ≥0) (n : ℕ)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∀ᵐ z ∂volume.prod P,
      ‖scalarItoMeshError K T n z‖ ≤
        ((itoTimeWindow T).indicator (fun _ => ((C+C : ℝ≥0) : ℝ)) z)^2 := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hKb] with z hz
  rw [scalarItoMeshError, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hmem : z ∈ itoTimeWindow T
  · have hs := predictableStepFunction_bound K T C n z hz
    rw [indicator_of_mem hmem] at hs
    rw [horizonIntegrand, indicator_of_mem hmem, indicator_of_mem hmem]
    have hbound := (norm_sub_le (predictableStepFunction K T n z) (K z.1.toNNReal z.2)).trans
      (add_le_add hs (hz z.1.toNNReal))
    simpa only [Real.norm_eq_abs, sq_abs, NNReal.coe_add] using
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
  · have hnot : z.1 ∉ Ioc 0 (T : ℝ) := hmem
    rw [predictableStepFunction_outside _ _ _ _ hnot, horizonIntegrand, indicator_of_notMem hmem,
      indicator_of_notMem hmem, sub_zero]

variable [IsProbabilityMeasure P]

/-- The stochastic left-sum error is exactly the predictable mesh error
integrated against the product measure. -/
theorem scalarItoLeftSum_squareError
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (n : ℕ) :
    let S := randomLeftSum B K T n
    let J := continuousLocalIto hB ℱ hBa hind K hKa hKc T
    MemLp (fun ω => S ω - J ω) 2 P ∧
      (∫ ω, (S ω - J ω)^2 ∂P) = ∫ z, scalarItoMeshError K T n z ∂volume.prod P ∧
      Integrable (scalarItoMeshError K T n) (volume.prod P) := by
  let hK2 := boundedAdapted_memLp_two ℱ K hKa C hKb
  let H := intervalInputInClosure ℱ P (predictableStepCombination ℱ K hKa hK2 T n)
  let G := continuousAdaptedInput ℱ K hKa hKc C T hKb
  let A := itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
  let S := randomLeftSum B K T n
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc T
  have hS : (A H : Ω → ℝ) =ᵐ[P] S := by
    rw [← uniformItoSumLp_eq_terminal hB.toIsPreBrownianReal ℱ hBa hind K hKa hK2 T n]
    exact uniformItoSumLp_coeFn hB.toIsPreBrownianReal ℱ hind K hKa hK2 T n
  have hJ : J =ᵐ[P] (A G : Ω → ℝ) :=
    continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind K hKa hKc C hKb T
  have hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] predictableStepFunction K T n :=
    predictableStepCombination_coeFn ℱ K hKa hK2 T n
  have hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T :=
    continuousAdaptedInput_coeFn ℱ K hKa hKc C T hKb
  have ho : (A (H-G) : Ω → ℝ) =ᵐ[P] fun ω => S ω - J ω := by
    rw [map_sub]
    exact (Lp.coeFn_sub (A H) (A G)).trans (hS.sub hJ.symm)
  have hi : ((H-G).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      fun z => predictableStepFunction K T n z - horizonIntegrand K T z :=
    (Lp.coeFn_sub H.val G.val).trans (hH.sub hG)
  refine ⟨(Lp.memLp _).ae_eq ho, ?_, ((Lp.memLp _).ae_eq hi).integrable_sq⟩
  calc
    _ = ∫ ω, (A (H-G) ω)^2 ∂P :=
      integral_congr_ae (ho.symm.mono fun _ h => congrArg (· ^ 2) h)
    _ = ∫ z, ((H-G).val z)^2 ∂volume.prod P :=
      itoTerminalIsometry_energy hB.toIsPreBrownianReal ℱ hBa hind (H-G)
    _ = _ := integral_congr_ae (hi.mono fun _ h => congrArg (· ^ 2) h)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
