import ISDE.Finite.StrictDoobLogSpectral
import ISDE.Finite.StrictDoobBrownianExtension
import ISDE.Finite.StrictDoobRealization
import ISDE.Finite.FiniteIntertwiningFromHorizon

/-! The strict determinant is the transition density of the actual
finite particle diffusion, and its adjacent intertwinings extend to
the whole closed chamber. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The original affine paths under the exact Vandermonde change of
measure solve (4) through the horizon, in the original joint filtration. -/
theorem exists_strictDoobParticle_horizon_realization (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (hT : 0 < T) :
    let Q := strictDoobHorizonLaw D η x T
    letI := isProbabilityMeasure_strictDoobHorizonLaw D η x T hT
    ∃ B : SourceBrownianBasis N (Fin N → Ω) Q,
      B.filtration = independentAffineDriverFiltration D N ∧
      iIndepFun (fun i w u => B.B i u w) Q ∧
        ∃ S : StrictParticleSolutionThrough B η x T,
          ∀ᵐ w ∂Q, ∀ u ≤ T, S.X u w =
            independentAffineProcess D (1-η/2-(N:ℝ)) x.val u w := by
  dsimp only
  obtain ⟨B,hℱ,hInd,he⟩ := exists_strictDoobBrownian_extension D η x T hT (strictDoobLogNoise D η x T)
    (stronglyAdapted_strictDoobLogNoise D η x T) (ae_continuous_strictDoobLogNoise D η x T)
    (ae_strictDoobLogNoise_zero D η x T)
    (fun _ _ hst ht => strictDoobLogNoise_increment D η x T hT hst ht)
  exact ⟨B,hℱ,hInd,exists_strictDoobParticle_of_logNoise_basis D η x T hT B hℱ he⟩

/-- Proposition 3.7, equation (78), for the actual finite spectral
semigroup with strictly positive simple initial row. -/
theorem finiteMatrix_hasFiniteDoobDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    HasFiniteDoobDensity D η N t ht ((finiteMatrixEigenvalueSemigroup η N).kernel t) := by
  apply finiteMatrix_hasFiniteDoobDensity_of_horizonRealization D η N t ht
  intro x
  obtain ⟨B,_,hInd,hS⟩ := exists_strictDoobParticle_horizon_realization D η x t ht
  exact ⟨B,hInd,hS⟩

/-- Theorem 3.9 for the actual finite spectral kernels, at every time
and on the closed chamber, including tied and zero initial rows. -/
theorem finiteMatrixEigenvalueSemigroup_intertwines (η : ℝ) (n : ℕ) (t : ℝ≥0) :
    positiveDALink n ∘ₖ (finiteMatrixEigenvalueSemigroup η (n+2)).kernel t =
      (finiteMatrixEigenvalueSemigroup η (n+1)).kernel t ∘ₖ positiveDALink n := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [(finiteMatrixEigenvalueSemigroup η (n+2)).zero, (finiteMatrixEigenvalueSemigroup η (n+1)).zero,
      Kernel.comp_id, Kernel.id_comp]
  let D := faithfulFilteredBrownianBasis 1
  exact finiteMatrixEigenvalueSemigroup_intertwines_of_strict_density D η n t ht
    (finiteMatrix_hasFiniteDoobDensity D η (n+1) t ht)
    (finiteMatrix_hasFiniteDoobDensity D η (n+2) t ht)

end ISDE.Finite
