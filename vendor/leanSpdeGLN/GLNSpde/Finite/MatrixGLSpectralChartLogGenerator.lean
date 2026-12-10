module

public import GLNSpde.Finite.MatrixGLSpectralChartLogCalculus

/-! Exact logarithmic characteristics of the actual simple Gram spectrum.
The unscaled 2*x diffusion produces correction two; the edge normalization
subsequently removes the additive 2*n drift. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

theorem glGramGenerator_fderiv_expression {n : ℕ} (θ : ℝ) (f : (MatrixDriver n → ℝ) → ℝ)
    (M : ComplexMatrix n) :
    glGramGenerator θ f M =
      fderiv ℝ f (coordinatesOfMatrix (glLeftGram M))
        (coordinatesOfMatrix ((2*(θ:ℂ)+2*(n:ℂ)) • glLeftGram M)) +
      (1/2:ℝ)*∑ a : MatrixDriver n,
        fderiv ℝ (fderiv ℝ f) (coordinatesOfMatrix (glLeftGram M))
          (coordinatesOfMatrix (glLeftGramDiffusion a M)) (coordinatesOfMatrix (glLeftGramDiffusion a M)) := by
  simp only [glGramGenerator,vectorPartial,vectorSecondPartial]
  rw [← clm_coordinate_expansion,clm_hessian_noise_expansion]

/-- The exact generator chain rule for log of a smooth nonzero Gram test. -/
theorem glGramGenerator_log_of_smoothAt {n : ℕ} (θ : ℝ) (f : (MatrixDriver n → ℝ) → ℝ)
    (M : ComplexMatrix n) (hf : ContDiffAt ℝ ∞ f (coordinatesOfMatrix (glLeftGram M)))
    (hzero : f (coordinatesOfMatrix (glLeftGram M)) ≠ 0) :
    glGramGenerator θ (fun z => Real.log (f z)) M =
      glGramGenerator θ f M/f (coordinatesOfMatrix (glLeftGram M)) -
      (1/2:ℝ)*(∑ a : MatrixDriver n,
        (fderiv ℝ f (coordinatesOfMatrix (glLeftGram M))
          (coordinatesOfMatrix (glLeftGramDiffusion a M)))^2)/(f (coordinatesOfMatrix (glLeftGram M)))^2 := by
  let z := coordinatesOfMatrix (glLeftGram M)
  let E := f z
  let H (a : MatrixDriver n) := fderiv ℝ (fderiv ℝ f) z
    (coordinatesOfMatrix (glLeftGramDiffusion a M)) (coordinatesOfMatrix (glLeftGramDiffusion a M))
  let D (a : MatrixDriver n) := fderiv ℝ f z (coordinatesOfMatrix (glLeftGramDiffusion a M))
  have hsum : (∑ a, (H a*E-(D a)^2)/E^2) = (∑ a, H a)/E-(∑ a, (D a)^2)/E^2 := by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul]
    dsimp only [E]
    field_simp
    <;> ring
  simp only [glGramGenerator_fderiv_expression,spectralChart_fderiv_log f _ _ hf hzero,
    spectralChart_hessian_log f _ _ hf hzero]
  change _ + (1/2:ℝ)*(∑ a, (H a*E-(D a)^2)/E^2) = _
  rw [hsum]
  dsimp only [E,H,D,z]
  field_simp
  <;> ring

/-- The actual positive simple log coordinate is a genuine smooth function
on a neighborhood of the actual Gram point. -/
theorem contDiffAt_spectralChartLogEigenvalue {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1) (i : Fin n)
    (hp : 0 < (glMatrix_sortedGram M).1 i) :
    ContDiffAt ℝ ∞ (fun z => Real.log (spectralChartEigenvalue i z))
      (coordinatesOfMatrix (glLeftGram M)) := by
  have hsimple : Function.Injective (fun j => spectralChartEigenvalue j (coordinatesOfMatrix (glLeftGram M))) := by
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hs
  apply (contDiffAt_spectralChartEigenvalue_of_simple _ i hsimple).log
  exact (spectralChart_cutoff_value M i (spectralChartEigenvalue i) Filter.EventuallyEq.rfl) ▸ hp.ne'

/-- The actual unscaled log spectral generator, including its exact
quadratic-variation correction. -/
theorem glGramGenerator_spectralChartLogEigenvalue {n : ℕ} (θ : ℝ) (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1)
    (hp : ∀ i, 0 < (glMatrix_sortedGram M).1 i) (i : Fin n) :
    glGramGenerator θ (fun z => Real.log (spectralChartEigenvalue i z)) M =
      4*glLogParticleDrift θ (fun j => Real.log ((glMatrix_sortedGram M).1 j)) i+2*(n:ℝ) := by
  let x := (glMatrix_sortedGram M).1
  have hval := spectralChart_cutoff_value M i (spectralChartEigenvalue i) Filter.EventuallyEq.rfl
  have hsimple : Function.Injective (fun j => spectralChartEigenvalue j (coordinatesOfMatrix (glLeftGram M))) := by
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hs
  have hf := contDiffAt_spectralChartEigenvalue_of_simple _ i hsimple
  have hn : spectralChartEigenvalue i (coordinatesOfMatrix (glLeftGram M)) ≠ 0 := hval.trans_ne (hp i).ne'
  have hcov := spectralChart_cutoff_edge_covariance M hs i i (spectralChartEigenvalue i)
    (spectralChartEigenvalue i) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  simp only [ite_true,← pow_two] at hcov
  rw [glGramGenerator_log_of_smoothAt θ _ M hf hn,hval,
    glGramGenerator_spectralChartEigenvalue M hs i θ]
  have hcorr : (1/2:ℝ)*(∑ a : MatrixDriver n,
      (fderiv ℝ (spectralChartEigenvalue i) (coordinatesOfMatrix (glLeftGram M))
        (coordinatesOfMatrix (glLeftGramDiffusion a M)))^2)/((glMatrix_sortedGram M).1 i)^2 = 2 := by
    apply (div_eq_iff (pow_ne_zero 2 (hp i).ne')).mpr
    linarith
  rw [hcorr]
  have he (j : Fin n) : Real.exp (Real.log (x j)) = x j := Real.exp_log (hp j)
  have hh := spectralChart_unscaled_log_drift θ (fun j => Real.log (x j)) i
  simp only [he] at hh
  exact hh

end GLNSpde
