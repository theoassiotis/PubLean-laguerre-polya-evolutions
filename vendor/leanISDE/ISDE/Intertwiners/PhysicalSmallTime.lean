import ISDE.Intertwiners.PhysicalGeneratorApproximation
import ISDE.Intertwiners.SemigroupPathModulus
import ISDE.Finite.MatrixFinitePathMarkov

/-! Apply the shared compact-time test modulus to the physical positive
spectral processes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ISDE

open ISDE.Finite

theorem inverseLaguerre_uniformSemigroupApproximation (η : ℝ)
    (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1))) :
    UniformSemigroupApproximation (isFeller_inverseLaguerreBoundarySemigroup η)
      (fun n => isFeller_finiteMatrixEigenvalueSemigroup η (n+1))
      (fun n => pullbackUnscaledCLM (Nat.succ_pos n)) :=
  fun f T _ hε => eventually_uniform_inverseLaguerre_semigroup_of_finite_symmetric_core η hC f T hε

/-- Each finite-level semigroup changes a pulled-back test by arbitrarily
little on a sufficiently short common time interval. -/
theorem exists_uniform_inverseLaguerre_small_time_of_finite_symmetric_core (η : ℝ)
    (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1))) (f : C₀(OmegaPlus, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : Time, 0 < δ ∧ ∀ (n : ℕ) (t : Time), t ≤ δ →
      ‖(isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator t
        (pullbackUnscaledCLM (Nat.succ_pos n) f) - pullbackUnscaledCLM (Nat.succ_pos n) f‖ < ε :=
  exists_uniform_small_time_of_semigroupApproximation (isFeller_inverseLaguerreBoundarySemigroup η)
    (fun n => isFeller_finiteMatrixEigenvalueSemigroup η (n+1))
    (fun n => pullbackUnscaledCLM (Nat.succ_pos n))
    (fun n => norm_pullbackUnscaled_le (Nat.succ_pos n))
    (inverseLaguerre_uniformSemigroupApproximation η hC) f hε

/-- Uniform scalar modulus on the actual finite spectral path laws,
including arbitrary mixtures of closed starts. -/
theorem exists_uniform_inverseLaguerre_test_modulus_of_finite_symmetric_core (η : ℝ)
    (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1))) (f : C₀(OmegaPlus, ℝ)) (hf : ‖f‖ ≤ 1)
    (T : Time) {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ d : Time, 0 < d ∧ ∀ n (ν : ProbabilityMeasure (WFin (n+1))),
      let μ := pathLaw (finiteMatrixSpectralPathFamily η (n+1)) ν
      let g := pullbackUnscaledCLM (Nat.succ_pos n) f
      μ.toMeasure (pathOscillationEvent g.toContinuousMap T d ε) ≤ r :=
  exists_uniform_test_modulus_of_semigroupApproximation (isFeller_inverseLaguerreBoundarySemigroup η)
    (fun n => isFeller_finiteMatrixEigenvalueSemigroup η (n+1))
    (fun n => pullbackUnscaledCLM (Nat.succ_pos n))
    (fun n => norm_pullbackUnscaled_le (Nat.succ_pos n))
    (inverseLaguerre_uniformSemigroupApproximation η hC)
    (fun n => finiteMatrixSpectralPathFamily η (n+1))
    (fun _ _ => by ext; rfl) f hf T hε hr

end ISDE
