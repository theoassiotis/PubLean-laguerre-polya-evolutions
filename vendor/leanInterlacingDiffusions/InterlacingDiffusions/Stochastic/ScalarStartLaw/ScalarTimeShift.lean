module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.GlobalScalarProducer
public import MatrixBougerol.CanonicalItoTimeShift

/-! Deterministic shifts of actual scalar stochastic equations. The restarted
initial state is the value of the original solution at the shift time. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

/-- The literal shift of a global zero-drift scalar solution satisfies the
canonical SDE driven by the future Brownian increments. The equation starts
at the actual random state at time `s` and holds at all elapsed times on
one full-measure event. -/
theorem globalScalarSolution_timeShift {σ : ℝ → ℝ} {hσc : Continuous σ} {x : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t, Z.path (s+t) ω = Z.path s ω +
      continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
        (fun t ω => σ (Z.path (s+t) ω))
        (fun t => hσc.comp_stronglyMeasurable (Z.adapted (s+t)))
        (Eventually.of_forall fun ω => hσc.comp ((Z.continuous_path ω).comp
          (continuous_const.add continuous_id))) t ω := by
  let K := fun t ω => σ (Z.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (Z.adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσc.comp (Z.continuous_path ω)
  have hs := continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc s
  filter_upwards [Z.equation, hs] with ω hZ hShift
  intro t
  rw [hZ (s+t), hZ s]
  change x + continuousLocalIto hB ℱ hBa hind K hKa hKc (s+t) ω =
    x + continuousLocalIto hB ℱ hBa hind K hKa hKc s ω +
      continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
        (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
        (shiftedIntegrand_continuous K hKc s) t ω
  rw [← hShift t]
  ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
