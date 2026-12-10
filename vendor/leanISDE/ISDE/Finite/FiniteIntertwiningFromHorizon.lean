import ISDE.Finite.FiniteParticleHorizonLawUniqueness
import ISDE.Finite.StrictDoobHorizonLaw
import ISDE.Finite.StrictDoobIntertwining

/-! The comparison required by Proposition 3.7. The remaining stochastic
premise is the literal particle equation under the weighted path law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An actual realization of the particle equation under each of the
weighted horizon measures gives density (78) for the physical semigroup. -/
theorem finiteMatrix_hasFiniteDoobDensity_of_horizonRealization
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (hRealize : ∀ x : strictPositiveFiniteChamber N,
      let Q := strictDoobHorizonLaw D η x t
      letI := isProbabilityMeasure_strictDoobHorizonLaw D η x t ht
      ∃ B : SourceBrownianBasis N (Fin N → Ω) Q,
        iIndepFun (fun i w u => B.B i u w) Q ∧
          ∃ S : StrictParticleSolutionThrough B η x t,
            ∀ᵐ w ∂Q, ∀ u ≤ t, S.X u w =
              independentAffineProcess D (1-η/2-(N:ℝ)) x.val u w) :
    HasFiniteDoobDensity D η N t ht ((finiteMatrixEigenvalueSemigroup η N).kernel t) := by
  intro y hy hypos
  let x : strictPositiveFiniteChamber N := ⟨y.val,hy,hypos⟩
  let Q := strictDoobHorizonLaw D η x t
  letI := isProbabilityMeasure_strictDoobHorizonLaw D η x t ht
  obtain ⟨B,hB,S,hS⟩ := hRealize x
  have h := S.terminal_law_eq_finiteMatrixEigenvalueSemigroup hB (le_rfl : t ≤ t)
  have hPath : S.X t =ᵐ[Q] independentAffineProcess D (1-η/2-(N:ℝ)) x.val t :=
    hS.mono fun _ hw => hw t le_rfl
  refine ⟨?_, ?_⟩
  · calc
      (((finiteMatrixEigenvalueSemigroup η N).kernel t y).map
          (Subtype.val : WFin N → Fin N → ℝ)) = Q.map (S.X t) := h.symm
      _ = Q.map (independentAffineProcess D (1-η/2-(N:ℝ)) x.val t) := Measure.map_congr hPath
      _ = (((strictDoobSemigroup D η N).kernel t x).map
          (Subtype.val : strictPositiveFiniteChamber N → Fin N → ℝ)) :=
        map_strictDoobHorizonLaw D η x t ht
      _ = _ := map_strictDoobSemigroup D η t ht x
  · exact ae_finiteDoobDensity_nonneg D η t ht x.property

/-- With the strict density identity, (100) holds for the actual spectral
kernels on all closed-chamber starts. -/
theorem finiteMatrixEigenvalueSemigroup_intertwines_of_strict_density
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (hsmall : HasFiniteDoobDensity D η (n+1) t ht ((finiteMatrixEigenvalueSemigroup η (n+1)).kernel t))
    (hlarge : HasFiniteDoobDensity D η (n+2) t ht ((finiteMatrixEigenvalueSemigroup η (n+2)).kernel t)) :
    positiveDALink n ∘ₖ (finiteMatrixEigenvalueSemigroup η (n+2)).kernel t =
      (finiteMatrixEigenvalueSemigroup η (n+1)).kernel t ∘ₖ positiveDALink n := by
  let := (finiteMatrixEigenvalueSemigroup η (n+1)).markov t
  let := (finiteMatrixEigenvalueSemigroup η (n+2)).markov t
  exact positiveDALink_intertwines_of_finiteDoobDensity_of_continuous D η n t ht _ _
    hsmall hlarge (continuous_finiteMatrixEigenvalueSemigroup_kernel η _ t)
    (continuous_finiteMatrixEigenvalueSemigroup_kernel η _ t)

end ISDE.Finite
