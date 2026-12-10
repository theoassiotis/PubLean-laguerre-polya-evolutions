module

public import GLNSpde.Finite.MatrixGLSpectralChartCutoff
public import GLNSpde.Finite.MatrixGLSmoothIto

/-! Local equality transfers the proved spectral derivative contract to
actual globally smooth cutoff tests, and gives their exact Gram generator
without supplied eigenvectors or perturbation formulae. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Every field of the exact framed derivative contract is local in the
test function. This transfers both genuine derivatives to a cutoff test. -/
theorem GLSpectralDerivativesInFrameAt.congr_of_eventuallyEq {n : ℕ}
    {E g : (MatrixDriver n → ℝ) → ℝ} {M U : ComplexMatrix n} {x : Fin n → ℝ} {i : Fin n}
    {D : (MatrixDriver n → ℝ) →L[ℝ] ℝ}
    {H : (MatrixDriver n → ℝ) →L[ℝ] ((MatrixDriver n → ℝ) →L[ℝ] ℝ)}
    (h : GLSpectralDerivativesInFrameAt E M U x i D H)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] E) :
    GLSpectralDerivativesInFrameAt g M U x i D H := {
  unitary := h.unitary
  diagonal := h.diagonal
  simple := h.simple
  value := hg.eq_of_nhds.trans h.value
  first := h.first.congr_of_eventuallyEq hg
  second := h.second.congr_of_eventuallyEq (hg.fderiv (𝕜 := ℝ))
  gradient := h.gradient
  hessian := h.hessian }

/-- A local cutoff test has exactly the actual simple spectral Gram
generator. No diagonalizing frame is an input. -/
theorem glGramGenerator_eq_spectral_of_eventuallyEq {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (OV.MatrixModel.eigenvalues ⟨glLeftGram M,glLeftGram_isHermitian M⟩).x)
    (i : Fin n) (θ : ℝ) (g : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] spectralChartEigenvalue i) :
    glGramGenerator θ g M =
      (2*θ+2*(n:ℝ))*(OV.MatrixModel.eigenvalues ⟨glLeftGram M,glLeftGram_isHermitian M⟩).x i +
        4*finiteInteraction 0 (OV.MatrixModel.eigenvalues ⟨glLeftGram M,glLeftGram_isHermitian M⟩).x i := by
  obtain ⟨U,hU⟩ := exists_spectralChartEigenvalue_derivativesInFrameAt M hs i
  exact glGramGenerator_eq_spectral M U _ i θ g _ _ (hU.congr_of_eventuallyEq hg)

/-- The actual ordered spectral coordinate itself has the same exact
pointwise generator at every simple Gram matrix. -/
theorem glGramGenerator_spectralChartEigenvalue {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (OV.MatrixModel.eigenvalues ⟨glLeftGram M,glLeftGram_isHermitian M⟩).x)
    (i : Fin n) (θ : ℝ) :
    glGramGenerator θ (spectralChartEigenvalue i) M =
      (2*θ+2*(n:ℝ))*(OV.MatrixModel.eigenvalues ⟨glLeftGram M,glLeftGram_isHermitian M⟩).x i +
        4*finiteInteraction 0 (OV.MatrixModel.eigenvalues ⟨glLeftGram M,glLeftGram_isHermitian M⟩).x i :=
  glGramGenerator_eq_spectral_of_eventuallyEq M hs i θ _ Filter.EventuallyEq.rfl

/-- A single globally smooth compactly supported cutoff test agrees with
the actual spectral coordinate, and all its derivatives, on an open
neighborhood of the chosen simple point. -/
theorem spectralChartEigenvalue_exists_local_test {n : ℕ}
    (z : MatrixDriver n → ℝ)
    (hs : Function.Injective (fun j => spectralChartEigenvalue j z)) (i : Fin n) :
    ∃ (g : (MatrixDriver n → ℝ) → ℝ) (S : Set (MatrixDriver n → ℝ)),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ IsOpen S ∧ z ∈ S ∧
      (∀ w ∈ S, Function.Injective (fun j => spectralChartEigenvalue j w)) ∧
      (∀ w ∈ S, g =ᶠ[𝓝 w] spectralChartEigenvalue i) := by
  obtain ⟨g,hg,hgc,hgs,hge⟩ := spectralChartEigenvalue_exists_contDiff_extension z hs i
  have hnear : {w | g =ᶠ[𝓝 w] spectralChartEigenvalue i} ∈ 𝓝 z := hge.eventuallyEq_nhds
  obtain ⟨S,hS,ho,hz⟩ := mem_nhds_iff.mp
    (inter_mem hnear ((isOpen_spectralChartSimpleSet n).mem_nhds hs))
  exact ⟨g,S,hg,hgc,ho,hz,(fun w hw => (hS hw).2),(fun w hw => (hS hw).1)⟩

end GLNSpde
