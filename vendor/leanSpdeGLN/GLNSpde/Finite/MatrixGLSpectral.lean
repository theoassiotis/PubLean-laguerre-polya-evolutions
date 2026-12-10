module

public import GLNSpde.Finite.MatrixGLGramIto
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import LaguerreEvolution.Internal.VectorItoDerivatives
import Mathlib.Tactic.Ring

/-! Exact simple-spectrum derivative contracts and their matrix-noise
contractions behind (7). The spectral differentiability contract is explicit:
this module does not assert that the ordered eigenvalue map satisfies it.
Proving that analytic spectral input remains a separate obligation. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.MultiplicativeCoordinates
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Exact local first- and second-derivative input for the i-th simple
Hermitian eigenvalue, expressed in real matrix coordinates. -/
structure GLSpectralDerivativesAt {n : ℕ}
    (E : (MatrixDriver n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ)) : Prop where
  simple : Function.Injective x
  value : E (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ))) = x i
  first : HasFDerivAt E D (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ)))
  second : HasFDerivAt (fderiv ℝ E) H (coordinatesOfMatrix (Matrix.diagonal fun k => (x k : ℂ)))
  gradient : ∀ V : ComplexMatrix n, V.IsHermitian → D (coordinatesOfMatrix V) = (V i i).re
  hessian : ∀ V : ComplexMatrix n, V.IsHermitian →
    H (coordinatesOfMatrix V) (coordinatesOfMatrix V) =
      2 * ∑ j ∈ Finset.univ.erase i, (V i j * V j i).re / (x i - x j)

/-- The actual left Gram diffusion directions are Hermitian. -/
theorem glLeftGramDiffusion_isHermitian {n : ℕ} (M : ComplexMatrix n) (a : MatrixDriver n) :
    (glLeftGramDiffusion a M).IsHermitian := by
  change (glLeftGramDiffusion a M)ᴴ = glLeftGramDiffusion a M
  simp [glLeftGramDiffusion, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.mul_assoc, add_comm]

/-- Every diagonal Gram diffusion coefficient is real. -/
theorem glLeftGramDiffusion_diagonal_im {n : ℕ} (M : ComplexMatrix n) (a : MatrixDriver n) (i : Fin n) :
    (glLeftGramDiffusion a M i i).im = 0 := by
  have hh := congrArg (fun V : ComplexMatrix n => (V i i).im)
    (glLeftGramDiffusion_isHermitian M a).eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
  linarith

/-- The real off-diagonal coefficient contraction needed by the Hessian
formula is 4 xᵢ xⱼ, with no missing complex-conjugation factor. -/
theorem glSpectral_offDiagonal_contraction {n : ℕ} (M : ComplexMatrix n) (x : Fin n → ℝ)
    (hGram : glLeftGram M = Matrix.diagonal fun k => (x k : ℂ)) (i j : Fin n) :
    (∑ a : MatrixDriver n, (glLeftGramDiffusion a M i j * glLeftGramDiffusion a M j i).re) =
      4 * x i * x j := by
  have hh := congrArg Complex.re (glLeftGram_bilinear_covariation M i j j i)
  simpa [hGram, Complex.re_sum] using hh

/-- The diagonal noises have covariance 4 xᵢ² δᵢⱼ before the edge time change. -/
theorem glSpectral_diagonal_contraction {n : ℕ} (M : ComplexMatrix n) (x : Fin n → ℝ)
    (hGram : glLeftGram M = Matrix.diagonal fun k => (x k : ℂ)) (i j : Fin n) :
    (∑ a : MatrixDriver n, (glLeftGramDiffusion a M i i).re *
      (glLeftGramDiffusion a M j j).re) = if i = j then 4 * (x i)^2 else 0 := by
  have hh := congrArg Complex.re (glLeftGram_bilinear_covariation M i i j j)
  simp only [Complex.re_sum, Complex.mul_re, glLeftGramDiffusion_diagonal_im,
    mul_zero, sub_zero] at hh
  rw [hGram] at hh
  by_cases hij : i = j
  · subst j
    simpa [pow_two, mul_assoc] using hh
  · simpa [Matrix.diagonal, hij, Ne.symm hij] using hh

/-- The exact Hessian contraction for the simple-spectrum formula. -/
theorem glSpectral_hessian_contraction {n : ℕ} (M : ComplexMatrix n) (x : Fin n → ℝ)
    (hGram : glLeftGram M = Matrix.diagonal fun k => (x k : ℂ)) (i : Fin n)
    (E : (MatrixDriver n → ℝ) → ℝ)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (h : GLSpectralDerivativesAt E x i D H) :
    (∑ a : MatrixDriver n, H (coordinatesOfMatrix (glLeftGramDiffusion a M))
      (coordinatesOfMatrix (glLeftGramDiffusion a M))) = 8 * finiteInteraction 0 x i := by
  simp_rw [h.hessian _ (glLeftGramDiffusion_isHermitian M _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_div, glSpectral_offDiagonal_contraction M x hGram]
  unfold finiteInteraction
  simp only [add_zero, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The left Gram matrix is Hermitian at every matrix, including singular
matrices and repeated spectra. -/
theorem glLeftGram_isHermitian {n : ℕ} (M : ComplexMatrix n) : (glLeftGram M).IsHermitian := by
  change (glLeftGram M)ᴴ = glLeftGram M
  simp [glLeftGram, Matrix.conjTranspose_mul]

/-- The first spectral derivative contracts the actual Gram drift exactly. -/
theorem glSpectral_gradient_drift_contraction {n : ℕ} (M : ComplexMatrix n) (x : Fin n → ℝ)
    (hGram : glLeftGram M = Matrix.diagonal fun k => (x k : ℂ)) (i : Fin n) (θ : ℝ)
    (E : (MatrixDriver n → ℝ) → ℝ)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (h : GLSpectralDerivativesAt E x i D H) :
    D (coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M)) =
      (2*θ + 2*(n : ℝ)) * x i := by
  have hHerm : ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M).IsHermitian := by
    change _ᴴ = _
    simp [Matrix.conjTranspose_smul, (glLeftGram_isHermitian M).eq, Complex.star_def]
  rw [h.gradient _ hHerm, hGram]
  simp

/-- After the exact edge time change and deterministic exponential factor,
the simple-spectrum generator is precisely the finite particle drift in (7). -/
theorem glSpectral_edge_generator_contraction {n : ℕ} (M : ComplexMatrix n) (x : Fin n → ℝ)
    (hGram : glLeftGram M = Matrix.diagonal fun k => (x k : ℂ)) (i : Fin n) (θ : ℝ)
    (E : (MatrixDriver n → ℝ) → ℝ)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (h : GLSpectralDerivativesAt E x i D H) :
    (1/4 : ℝ) * (D (coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M)) +
      (1/2 : ℝ) * ∑ a : MatrixDriver n, H (coordinatesOfMatrix (glLeftGramDiffusion a M))
        (coordinatesOfMatrix (glLeftGramDiffusion a M))) - (n : ℝ)/2 * x i =
      glFiniteDrift θ x i := by
  rw [glSpectral_gradient_drift_contraction M x hGram i θ E D H h,
    glSpectral_hessian_contraction M x hGram i E D H h]
  unfold glFiniteDrift
  ring

/-- The same edge scaling gives covariance xᵢ² δᵢⱼ, hence the diffusion
normalization xᵢ dBᵢ appearing in (7). -/
theorem glSpectral_edge_covariance_contraction {n : ℕ} (M : ComplexMatrix n) (x : Fin n → ℝ)
    (hGram : glLeftGram M = Matrix.diagonal fun k => (x k : ℂ)) (i j : Fin n)
    (Ei Ej : (MatrixDriver n → ℝ) → ℝ)
    (Di Dj : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (Hi Hj : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (hi : GLSpectralDerivativesAt Ei x i Di Hi) (hj : GLSpectralDerivativesAt Ej x j Dj Hj) :
    (1/4 : ℝ) * (∑ a : MatrixDriver n,
      Di (coordinatesOfMatrix (glLeftGramDiffusion a M)) *
        Dj (coordinatesOfMatrix (glLeftGramDiffusion a M))) = if i = j then (x i)^2 else 0 := by
  simp_rw [hi.gradient _ (glLeftGramDiffusion_isHermitian M _),
    hj.gradient _ (glLeftGramDiffusion_isHermitian M _)]
  rw [glSpectral_diagonal_contraction M x hGram]
  split_ifs <;> ring

/-- Left changes of frame act on the Gram matrix by conjugation. -/
theorem glLeftGram_leftMul {n : ℕ} (U M : ComplexMatrix n) :
    glLeftGram (U*M) = U * glLeftGram M * Uᴴ := by
  simp [glLeftGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The actual Gram noise transforms by the same left conjugation. -/
theorem glLeftGramDiffusion_leftMul {n : ℕ} (U M : ComplexMatrix n) (a : MatrixDriver n) :
    glLeftGramDiffusion a (U*M) = U * glLeftGramDiffusion a M * Uᴴ := by
  simp [glLeftGramDiffusion, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact spectral derivative input at an actual Gram matrix, in a unitary
eigenbasis. Both Fréchet derivative assertions concern the original matrix
coordinates; the displayed directional formulas are their conjugated forms. -/
structure GLSpectralDerivativesInFrameAt {n : ℕ}
    (E : (MatrixDriver n → ℝ) → ℝ) (M U : ComplexMatrix n) (x : Fin n → ℝ) (i : Fin n)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ)) : Prop where
  unitary : Uᴴ * U = 1 ∧ U * Uᴴ = 1
  diagonal : glLeftGram (U*M) = Matrix.diagonal fun k => (x k : ℂ)
  simple : Function.Injective x
  value : E (coordinatesOfMatrix (glLeftGram M)) = x i
  first : HasFDerivAt E D (coordinatesOfMatrix (glLeftGram M))
  second : HasFDerivAt (fderiv ℝ E) H (coordinatesOfMatrix (glLeftGram M))
  gradient : ∀ V : ComplexMatrix n, V.IsHermitian →
    D (coordinatesOfMatrix V) = ((U*V*Uᴴ) i i).re
  hessian : ∀ V : ComplexMatrix n, V.IsHermitian →
    H (coordinatesOfMatrix V) (coordinatesOfMatrix V) =
      2 * ∑ j ∈ Finset.univ.erase i,
        ((U*V*Uᴴ) i j * (U*V*Uᴴ) j i).re / (x i - x j)

/-- Framed first and second spectral derivatives give exactly the finite
particle generator after the edge time and exponential normalization. -/
theorem glSpectral_frame_edge_generator_contraction {n : ℕ} (M U : ComplexMatrix n)
    (x : Fin n → ℝ) (i : Fin n) (θ : ℝ) (E : (MatrixDriver n → ℝ) → ℝ)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (h : GLSpectralDerivativesInFrameAt E M U x i D H) :
    (1/4 : ℝ) * (D (coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M)) +
      (1/2 : ℝ) * ∑ a : MatrixDriver n, H (coordinatesOfMatrix (glLeftGramDiffusion a M))
        (coordinatesOfMatrix (glLeftGramDiffusion a M))) - (n : ℝ)/2 * x i =
      glFiniteDrift θ x i := by
  have hHerm : ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M).IsHermitian := by
    change _ᴴ = _
    simp [Matrix.conjTranspose_smul, (glLeftGram_isHermitian M).eq]
  have hg : D (coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M)) =
      (2*θ+2*(n : ℝ))*x i := by
    rw [h.gradient _ hHerm, Matrix.mul_smul, Matrix.smul_mul,
      ← glLeftGram_leftMul, h.diagonal]
    simp
  have hh : (∑ a : MatrixDriver n, H (coordinatesOfMatrix (glLeftGramDiffusion a M))
      (coordinatesOfMatrix (glLeftGramDiffusion a M))) = 8*finiteInteraction 0 x i := by
    simp_rw [h.hessian _ (glLeftGramDiffusion_isHermitian M _), ← glLeftGramDiffusion_leftMul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_div, glSpectral_offDiagonal_contraction (U*M) x h.diagonal]
    unfold finiteInteraction
    simp only [add_zero, Finset.mul_sum, mul_div_assoc]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hg, hh]
  unfold glFiniteDrift
  ring

/-- The framed gradient contractions identify the independent-coordinate
covariance normalization of the finite particle equation (7). -/
theorem glSpectral_frame_edge_covariance_contraction {n : ℕ} (M U : ComplexMatrix n)
    (x : Fin n → ℝ) (i j : Fin n) (Ei Ej : (MatrixDriver n → ℝ) → ℝ)
    (Di Dj : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (Hi Hj : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (hi : GLSpectralDerivativesInFrameAt Ei M U x i Di Hi)
    (hj : GLSpectralDerivativesInFrameAt Ej M U x j Dj Hj) :
    (1/4 : ℝ) * (∑ a : MatrixDriver n,
      Di (coordinatesOfMatrix (glLeftGramDiffusion a M)) *
        Dj (coordinatesOfMatrix (glLeftGramDiffusion a M))) = if i = j then (x i)^2 else 0 := by
  simp_rw [hi.gradient _ (glLeftGramDiffusion_isHermitian M _),
    hj.gradient _ (glLeftGramDiffusion_isHermitian M _), ← glLeftGramDiffusion_leftMul]
  rw [glSpectral_diagonal_contraction (U*M) x hi.diagonal]
  split_ifs <;> ring

/-- A real continuous linear functional is its exact finite coordinate sum. -/
theorem clm_coordinate_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    D v = ∑ c, D (Pi.single c 1) * v c := by
  have hv : (∑ c, v c • Pi.single c (1 : ℝ)) = v := by
    ext c
    simp [Pi.smul_apply, Pi.single_apply, eq_comm]
  calc
    D v = D (∑ c, v c • Pi.single c (1 : ℝ)) := by rw [hv]
    _ = _ := by simp [map_sum, mul_comm]

/-- The Hessian directional contraction is exactly its finite coordinate
bilinear sum, matching the checked vector Itô implementation. -/
theorem clm_hessian_coordinate_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (v : ι → ℝ) :
    H v v = ∑ c, ∑ d, H (Pi.single c 1) (Pi.single d 1) * v c * v d := by
  rw [clm_coordinate_expansion (H v) v]
  calc
    _ = ∑ d, (∑ c, H (Pi.single c 1) (Pi.single d 1) * v c) * v d := by
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      exact clm_coordinate_expansion (H.flip (Pi.single d 1)) v
    _ = _ := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm

/-- Coordinate contraction against a finite driver covariance agrees with
the sum of the actual Hessian directional contractions. -/
theorem clm_hessian_noise_expansion {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (H : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (v : κ → ι → ℝ) :
    (∑ c, ∑ d, H (Pi.single c 1) (Pi.single d 1) * ∑ a, v a c * v a d) =
      ∑ a, H (v a) (v a) := by
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ c, ∑ a, ∑ d, H (Pi.single c 1) (Pi.single d 1) * (v a c * v a d) := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, H (Pi.single c 1) (Pi.single d 1) * (v a c * v a d) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simpa only [mul_assoc] using (clm_hessian_coordinate_expansion H (v a)).symm

/-- The exact coordinate derivative expression in the checked finite-vector
Itô rule contracts to the unscaled spectral generator. Thus the directional
spectral contracts have a proved bridge to the implementation's partials. -/
theorem glSpectral_frame_vector_generator {n : ℕ} (M U : ComplexMatrix n)
    (x : Fin n → ℝ) (i : Fin n) (θ : ℝ) (E : (MatrixDriver n → ℝ) → ℝ)
    (D : (MatrixDriver n → ℝ) →L[ℝ] ℝ)
    (H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ))
    (h : GLSpectralDerivativesInFrameAt E M U x i D H) :
    (∑ c, vectorPartial E c (coordinatesOfMatrix (glLeftGram M)) *
        coordinatesOfMatrix ((2*(θ : ℂ) + 2*(n : ℂ)) • glLeftGram M) c) +
      (1/2 : ℝ) * ∑ c, ∑ d, vectorSecondPartial E c d (coordinatesOfMatrix (glLeftGram M)) *
        ∑ a : MatrixDriver n, coordinatesOfMatrix (glLeftGramDiffusion a M) c *
          coordinatesOfMatrix (glLeftGramDiffusion a M) d =
      (2*θ + 2*(n : ℝ))*x i + 4*finiteInteraction 0 x i := by
  simp only [vectorPartial, vectorSecondPartial, h.first.fderiv, h.second.fderiv]
  rw [← clm_coordinate_expansion, clm_hessian_noise_expansion]
  have hh := glSpectral_frame_edge_generator_contraction M U x i θ E D H h
  unfold glFiniteDrift at hh
  linarith

/-- The receiving right-Gram singular-value definition is exactly the
left-Gram characteristic-polynomial statement used by the proof. No
invertibility premise is needed for this finite polynomial bridge. -/
theorem squaredSingularValues_iff_leftGram {n : ℕ} (M : ComplexMatrix n) (x : WPlus n) :
    squaredSingularValues M x ↔
      Matrix.charpoly (glLeftGram M) = ∏ i, (Polynomial.X - Polynomial.C (x.1 i : ℂ)) := by
  unfold squaredSingularValues glLeftGram
  rw [Matrix.charpoly_mul_comm Mᴴ M]

end GLNSpde
