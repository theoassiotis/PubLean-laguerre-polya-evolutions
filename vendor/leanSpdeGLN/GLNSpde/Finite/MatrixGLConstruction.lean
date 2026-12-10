module

public import GLNSpde.Finite.MatrixGLTime
import Mathlib.Tactic.Ring

/-! Actual construction of the matrix equation (3) at the paper's complex
Brownian normalization. This raw-process stage precedes continuous-path
bundling and the receiving law representation. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.FiniteBrownianFiltration

namespace GLNSpde

open Draft

/-- The source filtration observed at twice the paper time. -/
def matrixDoubleFiltration {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) : Filtration Time mΩ where
  seq t := F (2*t)
  mono' _ _ h := F.mono (by gcongr)
  le' t := F.le (2*t)

set_option backward.isDefEq.respectTransparency false in
private theorem matrix_residual_coordinate {n : ℕ}
    (Z : Time → MatrixDriver n → ℝ) (hZ : Continuous Z)
    (θ : ℝ) (i j : Fin n) (T : Time) (r : Bool) :
    coordinatesOfMatrix
      (matrixOfCoordinates (Z (2*T)) - matrixOfCoordinates (Z 0) -
        (Matrix.of fun i j => timeIntegral (fun t => (θ : ℂ) * matrixOfCoordinates (Z (2*t)) i j) T))
      (i,j,r) = Z (2*T) (i,j,r) - Z 0 (i,j,r) -
        timeIntegral (fun t => (θ/2)*Z t (i,j,r)) (2*T) := by
  have hc : Continuous (fun t => (θ : ℂ) * matrixOfCoordinates (Z (2*t)) i j) := by
    have hz : Continuous (fun t : Time => Z (2*t)) := hZ.comp (continuous_const.mul continuous_id)
    have hm := MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates.comp hz
    exact continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hm))
  cases r <;> simp only [coordinatesOfMatrix, Bool.false_eq_true, ↓reduceIte,
    Matrix.sub_apply, Matrix.of_apply, Complex.sub_re, Complex.sub_im]
  · rw [timeIntegral_re _ hc]
    simp only [matrixOfCoordinates, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [timeIntegral_native_drift]
  · rw [timeIntegral_im _ hc]
    simp only [matrixOfCoordinates, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [timeIntegral_native_drift]

/-- Independent Brownian coordinates construct an actual everywhere-invertible
a.e. continuous matrix process satisfying the complex dyadic weak equation (3).
Its identity initial matrix is constructed, rather than supplied as an SDE input. -/
theorem exists_paper_matrix_raw {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (θ : ℝ) :
    ∃ M : Process Ω (ComplexMatrix n),
      StronglyAdapted (matrixDoubleFiltration (naturalFiltration mB)) M ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
      (∀ᵐ ω ∂P, M 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω)) ∧
      ∀ i j T, TendstoInMeasure P
        (fun m => rawGLMatrixItoSum M
          (fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω) i j T m) atTop
        (fun ω => M T ω i j - M 0 ω i j -
          timeIntegral (fun t => (θ : ℂ) * M t ω i j) T) := by
  obtain ⟨Z, hZa, hZc, hZ0, hZu, hZI⟩ := exists_native_matrix_dyadic n B hB mB hpath (θ/2)
  let M : Process Ω (ComplexMatrix n) := fun t ω => matrixOfCoordinates (Z (2*t) ω)
  have hMa : StronglyAdapted (matrixDoubleFiltration (naturalFiltration mB)) M := fun t =>
    MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZa (2*t))
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := hZc.mono fun ω hc =>
    MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates.comp
      (hc.comp (continuous_const.mul continuous_id))
  refine ⟨M, hMa, hMc, ?_, hZu.mono (fun ω h t => h (2*t)), ?_⟩
  · simpa only [M, mul_zero] using hZ0
  · intro i j T
    have hMm (t) : Measurable (M t) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact (((continuous_apply j).comp ((continuous_apply i).comp
        MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates)).comp_stronglyMeasurable
          ((hZa (2*t)).mono ((naturalFiltration mB).le (2*t)))).measurable
    apply complex_tendstoInMeasure_of_parts
    · intro m
      exact rawGLMatrixItoSum_measurable M _ hMm
        (fun a t => measurable_const.mul (mB a (2*t))) i j T m
    all_goals
      have hs (r : Bool) :
          TendstoInMeasure P
            (fun m ω => coordinatesOfMatrix
              (fun i j => rawGLMatrixItoSum M
                (fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω) i j T m ω)
              (i,j,r)) atTop
            (fun ω => coordinatesOfMatrix
              (M T ω - M 0 ω - (Matrix.of fun i j => timeIntegral (fun t => (θ : ℂ) * M t ω i j) T)) (i,j,r)) := by
        apply (hZI (i,j,r) (2*T)).congr
        · intro m
          exact Eventually.of_forall fun ω => (scaledMatrixItoSum_coordinate Z B i j r T m ω).symm
        · filter_upwards [hZc] with ω hc
          simpa only [M, mul_zero] using (matrix_residual_coordinate (fun t => Z t ω) hc θ i j T r).symm
    · simpa [coordinatesOfMatrix] using hs false
    · simpa [coordinatesOfMatrix] using hs true

end GLNSpde
