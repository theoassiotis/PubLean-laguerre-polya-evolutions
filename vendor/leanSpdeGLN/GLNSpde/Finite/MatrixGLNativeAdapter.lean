module

public import GLNSpde.Finite.MatrixGLCanonical
public import MatrixBougerol.MatrixMultiplicativeUniqueness

/-! Exact receiving weak-equation adapter for any actual native matrix
solution, including the matrix produced by the checked restart theorem. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixMultiplicativeUniqueness MatrixBougerol.MatrixItoProduct

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Actual native canonical matrix equations imply convergence of the
literal native coordinate dyadic meshes. -/
theorem nativeMatrix_canonical_dyadic {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (ν : ℝ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB F hBa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    ∀ c T, TendstoInMeasure P
      (fun m => nativeMatrixCoordinateSum (fun t ω => coordinatesOfMatrix (M t ω)) B c T m) atTop
      (fun ω => coordinatesOfMatrix (M T ω) c - coordinatesOfMatrix (M 0 ω) c -
        timeIntegral (fun t => ν*coordinatesOfMatrix (M t ω) c) T) := by
  let Z := fun t ω => coordinatesOfMatrix (M t ω)
  have hZa : StronglyAdapted F Z := fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc
  intro c T
  let K := fun a t ω => diffusionCoordinates a (Z t ω) c
  have hKa (a) : StronglyAdapted F (K a) := fun t =>
    (lipschitzWith_diffusionCoordinate a c).continuous.comp_stronglyMeasurable (hZa t)
  have hKc (a) : ∀ᵐ ω ∂P, Continuous (fun t => K a t ω) :=
    hZc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a c).continuous.comp hc
  have hBm (a t) : Measurable (B a t) := ((hBa a t).mono (F.le t)).measurable
  have hm (a m) : Measurable (itoSum (K a) (B a) T m) := by
    unfold itoSum
    apply Finset.measurable_sum
    intro k _
    exact (((hKa a _).mono (F.le _)).measurable.mul ((hBm a _).sub (hBm a _)))
  have hs := MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun a m => itoSum (K a) (B a) T m)
    (fun a => continuousLocalIto (hB a) F (hBa a) (hind a) (K a) (hKa a) (hKc a) T)
    (fun a _ m => (hm a m).aestronglyMeasurable)
    (fun a _ => dyadicItoSum_tendstoInMeasure (hB a) F (hBa a) (hind a) (K a) (hKa a) (hKc a) T)
  have he : (fun ω => coordinatesOfMatrix (M T ω) c - coordinatesOfMatrix (M 0 ω) c -
        timeIntegral (fun t => ν*coordinatesOfMatrix (M t ω) c) T) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a) (K a) (hKa a) (hKc a) T ω := by
    rcases c with ⟨i,j,r⟩
    have hh := hMI r i j T
    rw [forwardIntegral_coordinates B hB F hBa hind M hMa hMc r i j] at hh
    cases r <;> simpa [Z, K, timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg,
      matrixEntryCoordinate, MatrixBougerol.ComplexItoProduct.complexCoordinate,
      coordinatesOfMatrix, Matrix.smul_apply, Complex.real_smul] using hh
  exact hs.congr (fun _ => EventuallyEq.rfl) he.symm

/-- Exact time doubling converts an arbitrary actual native canonical matrix
solution at drift θ/2 into the paper's complex dyadic weak equation (3). -/
theorem nativeMatrix_paper_dyadic {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (θ : ℝ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (mM : ∀ t, Measurable (M t))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (θ/2) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB F hBa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    ∀ i j T, TendstoInMeasure P
      (fun m => rawGLMatrixItoSum (fun t ω => M (2*t) ω)
        (fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω) i j T m) atTop
      (fun ω => M (2*T) ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ)*M (2*t) ω i j) T) := by
  have hn := nativeMatrix_canonical_dyadic B hB F hBa hind (θ/2) M hMa hMc hMI
  intro i j T
  let D := fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω
  have hBm (a t) : Measurable (D a t) := measurable_const.mul (((hBa a (2*t)).mono (F.le (2*t))).measurable)
  have hm (m) : Measurable (rawGLMatrixItoSum (fun t ω => M (2*t) ω) D i j T m) :=
    rawGLMatrixItoSum_measurable _ D (fun t => mM (2*t)) hBm i j T m
  apply complex_tendstoInMeasure_of_parts _ _ hm
  all_goals
    have hc (r : Bool) : TendstoInMeasure P
        (fun m ω => if r then (rawGLMatrixItoSum (fun t ω => M (2*t) ω) D i j T m ω).im
          else (rawGLMatrixItoSum (fun t ω => M (2*t) ω) D i j T m ω).re) atTop
        (fun ω => if r then (M (2*T) ω i j - M 0 ω i j -
          timeIntegral (fun t => (θ : ℂ)*M (2*t) ω i j) T).im else
          (M (2*T) ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ)*M (2*t) ω i j) T).re) := by
      apply (hn (i,j,r) (2*T)).congr
      · intro m
        exact Eventually.of_forall fun ω => by
          have hh := scaledMatrixItoSum_coordinate (fun t ω => coordinatesOfMatrix (M t ω)) B i j r T m ω
          simpa only [matrixOfCoordinates_coordinatesOfMatrix, coordinatesOfMatrix] using hh.symm
      · filter_upwards [hMc] with ω hω
        have hcont : Continuous (fun t => (θ : ℂ)*M (2*t) ω i j) :=
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp
            (hω.comp (continuous_const.mul continuous_id))))
        cases r <;> simp only [coordinatesOfMatrix, Bool.false_eq_true, ↓reduceIte,
          Complex.sub_re, Complex.sub_im]
        · rw [timeIntegral_re _ hcont, timeIntegral_native_drift]
          simp
        · rw [timeIntegral_im _ hcont, timeIntegral_native_drift]
          simp
  · exact hc false
  · exact hc true

end GLNSpde
