import ISDE.Finite.MatrixAffineMarkov
import ISDE.Finite.MatrixSpectralC0

/-! Continuous finite spectral path laws, using the very same affine process
as the closed-chamber transition kernels. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

set_option maxHeartbeats 1000000

local notation "Ωₘ[" n "]" => FaithfulBrownianSpace (Fintype.card (MatrixDriver n))
local notation "Pₘ[" n "]" => faithfulBrownianMeasure (Fintype.card (MatrixDriver n))

private theorem exists_matrixAffineGoodSet (η : ℝ) :
    ∃ A : Set Ωₘ[N], MeasurableSet A ∧ Pₘ[N] Aᶜ = 0 ∧
      ∀ w ∈ A, Continuous (fun t => (matrixCanonicalMultiplicative η N).affineParameters t w) ∧
        (matrixCanonicalMultiplicative η N).affineParameters 0 w = (1, zeroPositiveHermitian N) := by
  let S := matrixCanonicalMultiplicative η N
  let D : Set Ωₘ[N] := {w | ¬(Continuous (fun t => S.affineParameters t w) ∧
    S.affineParameters 0 w = (1, zeroPositiveHermitian N))}
  have hD : Pₘ[N] D = 0 := ae_iff.mp (S.affineParameters_continuous.and S.affineParameters_zero)
  obtain ⟨B, hDB, hB, hB0⟩ := exists_measurable_superset_of_null hD
  refine ⟨Bᶜ, hB.compl, by simpa using hB0, fun w hw => ?_⟩
  by_contra hbad
  exact hw (hDB hbad)

private noncomputable def matrixAffineGoodSet (η : ℝ) (N : ℕ) : Set Ωₘ[N] :=
  Classical.choose (exists_matrixAffineGoodSet (N := N) η)

private theorem matrixAffineGoodSet_spec (η : ℝ) :
    MeasurableSet (matrixAffineGoodSet η N) ∧ Pₘ[N] (matrixAffineGoodSet η N)ᶜ = 0 ∧
      ∀ w ∈ matrixAffineGoodSet η N,
        Continuous (fun t => (matrixCanonicalMultiplicative η N).affineParameters t w) ∧
        (matrixCanonicalMultiplicative η N).affineParameters 0 w = (1, zeroPositiveHermitian N) :=
  Classical.choose_spec (exists_matrixAffineGoodSet (N := N) η)

private theorem ae_mem_matrixAffineGoodSet (η : ℝ) :
    ∀ᵐ w ∂Pₘ[N], w ∈ matrixAffineGoodSet η N := by
  rw [ae_iff]
  exact (matrixAffineGoodSet_spec (N := N) η).2.1

/-- A continuous version of the affine parameters. On the measurable
exceptional set the parameter path is constant at the identity. -/
noncomputable def matrixContinuousAffineParameters (η : ℝ) (w : Ωₘ[N]) :
    Path (PositiveMatrixAffineParameters N) := by
  classical
  exact if hw : w ∈ matrixAffineGoodSet η N then
    ⟨fun t => (matrixCanonicalMultiplicative η N).affineParameters t w,
      ((matrixAffineGoodSet_spec η).2.2 w hw).1⟩
  else ContinuousMap.const _ (1, zeroPositiveHermitian N)

theorem matrixContinuousAffineParameters_zero (η : ℝ) (w : Ωₘ[N]) :
    matrixContinuousAffineParameters η w 0 = (1, zeroPositiveHermitian N) := by
  classical
  by_cases hw : w ∈ matrixAffineGoodSet η N
  · rw [matrixContinuousAffineParameters, dite_eq_left hw]
    exact ((matrixAffineGoodSet_spec η).2.2 w hw).2
  · simp [matrixContinuousAffineParameters, hw]

theorem ae_matrixContinuousAffineParameters (η : ℝ) :
    ∀ᵐ w ∂Pₘ[N], ∀ t, matrixContinuousAffineParameters η w t =
      (matrixCanonicalMultiplicative η N).affineParameters t w := by
  classical
  filter_upwards [ae_mem_matrixAffineGoodSet (N := N) η] with w hw t
  simp [matrixContinuousAffineParameters, hw]

theorem measurable_matrixContinuousAffineParameters (η : ℝ) :
    Measurable (matrixContinuousAffineParameters (N := N) η) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h : (fun w : Ωₘ[N] => matrixContinuousAffineParameters η w t) =
      fun w => if w ∈ matrixAffineGoodSet η N then
        (matrixCanonicalMultiplicative η N).affineParameters t w
      else (1, zeroPositiveHermitian N) := by
    funext w
    by_cases hw : w ∈ matrixAffineGoodSet η N <;> simp [matrixContinuousAffineParameters, hw]
  rw [h]
  exact ((matrixCanonicalMultiplicative η N).measurable_affineParameters t).ite
    (matrixAffineGoodSet_spec η).1 measurable_const

/-- Continuous ordered eigenvalues from every closed nonnegative initial row. -/
noncomputable def finiteMatrixSpectralPath (η : ℝ) (x : WFin N) (w : Ωₘ[N]) : Path (WFin N) :=
  ⟨fun t => positiveHermitianEigenvalues
    (matrixAffineEvaluate (positiveHermitianDiagonal x, matrixContinuousAffineParameters η w t)),
    continuous_positiveHermitianEigenvalues.comp (continuous_matrixAffineEvaluate.comp
      (continuous_const.prodMk (matrixContinuousAffineParameters η w).continuous))⟩

theorem measurable_finiteMatrixSpectralPath (η : ℝ) :
    Measurable (fun p : WFin N × Ωₘ[N] => finiteMatrixSpectralPath η p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact continuous_positiveHermitianEigenvalues.measurable.comp
    (continuous_matrixAffineEvaluate.measurable.comp
      ((continuous_positiveHermitianDiagonal.measurable.comp measurable_fst).prodMk
        ((ContinuousMap.measurable_eval t).comp
          ((measurable_matrixContinuousAffineParameters η).comp measurable_snd))))

theorem measurable_finiteMatrixSpectralPath_apply (η : ℝ) (x : WFin N) :
    Measurable (finiteMatrixSpectralPath η x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact continuous_positiveHermitianEigenvalues.measurable.comp
    (continuous_matrixAffineEvaluate.measurable.comp
      (measurable_const.prodMk ((ContinuousMap.measurable_eval t).comp
        (measurable_matrixContinuousAffineParameters (N := N) η))))

@[simp] theorem finiteMatrixSpectralPath_zero (η : ℝ) (x : WFin N) (w : Ωₘ[N]) :
    finiteMatrixSpectralPath η x w 0 = x := by
  have h : matrixAffineEvaluate (positiveHermitianDiagonal x, (1, zeroPositiveHermitian N)) =
      positiveHermitianDiagonal x := by
    apply Subtype.ext
    apply Subtype.ext
    simp [matrixAffineEvaluate, positiveHermitianAffine_coe, zeroPositiveHermitian]
  change positiveHermitianEigenvalues (matrixAffineEvaluate
    (positiveHermitianDiagonal x, matrixContinuousAffineParameters η w 0)) = x
  rw [matrixContinuousAffineParameters_zero, h, positiveHermitianEigenvalues_diagonal]

/-- The probability kernel of the continuous finite spectral paths. -/
noncomputable def finiteMatrixSpectralPathKernel (η : ℝ) (N : ℕ) :
    Kernel (WFin N) (Path (WFin N)) :=
  (Kernel.id ×ₖ Kernel.const (WFin N) Pₘ[N]).map (fun p => finiteMatrixSpectralPath η p.1 p.2)

instance isMarkovKernel_finiteMatrixSpectralPathKernel (η : ℝ) (N : ℕ) :
    IsMarkovKernel (finiteMatrixSpectralPathKernel η N) :=
  Kernel.IsMarkovKernel.map _ (measurable_finiteMatrixSpectralPath η)

private theorem kernel_map_const_product {E F W : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace W] (μ : Measure W) [IsFiniteMeasure μ]
    (g : E × W → F) (hg : Measurable g) (x : E) :
    ((Kernel.id ×ₖ Kernel.const E μ).map g) x = μ.map (fun w => g (x,w)) := by
  have hPair : Measurable (fun w : W => (x,w)) := measurable_const.prodMk measurable_id
  have hgx : Measurable (fun w : W => g (x,w)) := hg.comp hPair
  apply Measure.ext
  intro A hA
  rw [Kernel.map_apply' _ hg _ hA, Kernel.id_prod_apply' _ _ (hg hA), Kernel.const_apply,
    Measure.map_apply hgx hA]
  rfl

theorem finiteMatrixSpectralPathKernel_apply (η : ℝ) (x : WFin N) :
    finiteMatrixSpectralPathKernel η N x = (Pₘ[N]).map (finiteMatrixSpectralPath η x) :=
  kernel_map_const_product Pₘ[N] (fun p : WFin N × Ωₘ[N] => finiteMatrixSpectralPath η p.1 p.2)
    (measurable_finiteMatrixSpectralPath η) x

theorem finiteMatrixSpectralPathKernel_starts (η : ℝ) (x : WFin N) :
    (finiteMatrixSpectralPathKernel η N x).map (fun p => p 0) = Measure.dirac x := by
  rw [finiteMatrixSpectralPathKernel_apply, Measure.map_map (ContinuousMap.measurable_eval 0)
    (measurable_finiteMatrixSpectralPath_apply η x)]
  simp only [Function.comp_def, finiteMatrixSpectralPath_zero, Measure.map_const, measure_univ, one_smul]

/-- A canonical spectral path is the ordered spectrum of every matrix
solution (74) on the same source with the prescribed diagonal start. -/
theorem ae_finiteMatrixSpectralPath_eq_solution (η : ℝ) (x : WFin N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η (positiveHermitianDiagonal x).val) :
    ∀ᵐ w ∂Pₘ[N], ∀ t, (finiteMatrixSpectralPath η x w t).val =
      orderedHermitianEigenvalues (X.matrix t w) := by
  let H := positiveHermitianDiagonal x
  let S := matrixCanonicalMultiplicative η N
  filter_upwards [ae_matrixContinuousAffineParameters (N := N) η, S.affineParameters_exact,
    S.inverse_eq_inv, matrixSDESolution_eq_affineRepresentation X S] with w hp he hi hX
  intro t
  change orderedHermitianEigenvalues
    ((matrixAffineEvaluate (H, matrixContinuousAffineParameters η w t)).val : Hermitian N) = _
  congr 1
  apply Subtype.ext
  have hp' : matrixContinuousAffineParameters η w t = S.affineParameters t w := hp t
  rw [hp']
  simp only [matrixAffineEvaluate, positiveHermitianAffine_coe, (he t).1, (he t).2,
    hX t, matrixAffineRepresentation, (hi t).2]
  rfl

end ISDE.Finite
