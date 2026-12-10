module

public import GLNSpde.Finite.MatrixGLCanonical

/-! Actual matrix Itô product calculation behind the left Gram dynamics
in Proposition 2.1, equations (3)–(7). -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.MatrixProcessAdjoint
open MatrixBougerol.ContinuousMatrixItoProduct

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Continuity of the exact matrix coefficient of the left Gram process. -/
theorem continuous_glLeftGramDiffusion {n : ℕ} (a : MatrixDriver n) :
    Continuous (glLeftGramDiffusion a) := by
  unfold glLeftGramDiffusion
  fun_prop

/-- Adaptedness of the exact matrix coefficient of the left Gram process. -/
theorem glLeftGramDiffusion_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n))
    (hMa : StronglyAdapted F M) (a : MatrixDriver n) :
    StronglyAdapted F (fun t ω => glLeftGramDiffusion a (M t ω)) := fun t =>
  (continuous_glLeftGramDiffusion a).comp_stronglyMeasurable (hMa t)

/-- Continuity of the exact matrix coefficient of the left Gram process. -/
theorem glLeftGramDiffusion_continuous {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (M : Process Ω (ComplexMatrix n))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (a : MatrixDriver n) :
    ∀ᵐ ω ∂P, Continuous (fun t => glLeftGramDiffusion a (M t ω)) :=
  hMc.mono fun _ hc => (continuous_glLeftGramDiffusion a).comp hc

/-- The diffusion product rule gives exactly the left Gram coefficient. -/
theorem glLeftGram_product_diffusion {n : ℕ} (M : ComplexMatrix n) (a : MatrixDriver n) :
    M * (glMatrixDiffusion a M)ᴴ + glMatrixDiffusion a M * Mᴴ = glLeftGramDiffusion a M := by
  simp only [glMatrixDiffusion, glLeftGramDiffusion, Matrix.conjTranspose_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  exact add_comm _ _




theorem glMatrix_leftGram_ito {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance)
      (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      matrixEntryCoordinate (fun t ω => glLeftGram (M t ω)) r i j T ω -
        matrixEntryCoordinate (fun t ω => glLeftGram (M t ω)) r i j 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => (2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram (M t ω)) r i j u.toNNReal ω) +
      MatrixBougerol.VariationIto.coordinateItoSum hB F hBa hind
        (fun a t ω => glLeftGramDiffusion a (M t ω))
        (glLeftGramDiffusion_adapted F M hMa) (glLeftGramDiffusion_continuous M hMc) r i j T ω := by
  let σ := fun a t ω => glMatrixDiffusion a (M t ω)
  have hσa := glMatrixDiffusion_adapted F M hMa
  have hσc := glMatrixDiffusion_continuous M hMc
  let Y := fun t ω => (M t ω)ᴴ
  let a := fun t ω => (θ : ℂ) • M t ω
  let b := fun t ω => (a t ω)ᴴ
  let τ := fun q t ω => (σ q t ω)ᴴ
  have hYa : StronglyAdapted F Y := adjoint_adapted F M hMa
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := adjoint_continuous M hMc
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω) := hMc.mono fun ω hc =>
    hc.const_smul (θ : ℂ)
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => b t ω) := adjoint_continuous a hac
  have hτa : ∀ q, StronglyAdapted F (τ q) := fun q => adjoint_adapted F (σ q) (hσa q)
  have hτc : ∀ q, ∀ᵐ ω ∂P, Continuous (fun t => τ q t ω) :=
    fun q => adjoint_continuous (σ q) (hσc q)
  have hXI := rawGLMatrix_canonical B hB F hBa hind M hMa hMc θ hMI
  have hYI := matrix_adjoint_sde hB F hBa hind σ hσa hσc M a hXI
  have hp := matrix_process_product_ito B hB F hBa hind hcross hjoint M a Y b
    (matrixEntryCoordinate_adapted F M hMa) (matrixEntryCoordinate_adapted F Y hYa)
    (matrixEntryCoordinate_continuous M hMc) (matrixEntryCoordinate_continuous Y hYc)
    (matrixEntryCoordinate_continuous a hac) (matrixEntryCoordinate_continuous b hbc)
    σ τ (fun q => matrixEntryCoordinate_adapted F (σ q) (hσa q))
    (fun q => matrixEntryCoordinate_adapted F (τ q) (hτa q))
    (fun q => matrixEntryCoordinate_continuous (σ q) (hσc q))
    (fun q => matrixEntryCoordinate_continuous (τ q) (hτc q)) hXI hYI
  have hcoeff (q) : (fun t ω => M t ω * τ q t ω + σ q t ω * Y t ω) =
      (fun t ω => glLeftGramDiffusion q (M t ω)) := by
    funext t ω
    exact glLeftGram_product_diffusion (M t ω) q
  have hIt (q r i j) := continuousLocalIto_eq_of_integrand_eq (hB q) F (hBa q) (hind q)
    (matrixEntryCoordinate (fun t ω => M t ω * τ q t ω + σ q t ω * Y t ω) r i j)
    (matrixEntryCoordinate (fun t ω => glLeftGramDiffusion q (M t ω)) r i j)
    (matrixProductDiffusion_adapted F M (σ q) Y (τ q)
      (matrixEntryCoordinate_adapted F M hMa) (matrixEntryCoordinate_adapted F Y hYa)
      (matrixEntryCoordinate_adapted F (σ q) (hσa q))
      (matrixEntryCoordinate_adapted F (τ q) (hτa q)) r i j)
    (matrixEntryCoordinate_adapted F _ (glLeftGramDiffusion_adapted F M hMa q) r i j)
    (matrixProductDiffusion_continuous M (σ q) Y (τ q)
      (matrixEntryCoordinate_continuous M hMc) (matrixEntryCoordinate_continuous Y hYc)
      (matrixEntryCoordinate_continuous (σ q) (hσc q))
      (matrixEntryCoordinate_continuous (τ q) (hτc q)) r i j)
    (matrixEntryCoordinate_continuous _ (glLeftGramDiffusion_continuous M hMc q) r i j)
    (by rw [hcoeff q])
  have hd : (fun t ω => M t ω * b t ω + a t ω * Y t ω + ∑ q, σ q t ω * τ q t ω) =
      (fun t ω => (2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram (M t ω)) := by
    funext t ω
    exact glLeftGram_drift θ (M t ω)
  filter_upwards [hp] with ω hpω
  intro T r i j
  change matrixEntryCoordinate (fun t ω => M t ω * Y t ω) r i j T ω -
    matrixEntryCoordinate (fun t ω => M t ω * Y t ω) r i j 0 ω = _
  rw [hpω T r i j, hd]
  congr 1
  unfold MatrixBougerol.VariationIto.coordinateItoSum
  apply Finset.sum_congr rfl
  intro q _
  exact congrFun (congrFun (hIt q r i j) T) ω

end GLNSpde
