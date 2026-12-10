module

public import GLNSpde.Finite.MatrixGLSpectralChartEigenvector
public import GLNSpde.Finite.MatrixGLSpectralChartCalculus

/-! Straight Hermitian perturbations of the actual ordered eigenvalue and
adjugate eigenvector. These are the curves used for the second derivative. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

noncomputable def spectralChartLine {n : ℕ} (x : Fin n → ℝ) (V : ComplexMatrix n) (t : ℝ) :
    MatrixDriver n → ℝ :=
  coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ)) + t • coordinatesOfMatrix V

@[simp] theorem spectralChartLine_zero {n : ℕ} (x : Fin n → ℝ) (V : ComplexMatrix n) :
    spectralChartLine x V 0 = coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ)) := by
  simp [spectralChartLine]

theorem contDiff_spectralChartLine {n : ℕ} (x : Fin n → ℝ) (V : ComplexMatrix n) :
    ContDiff ℝ ∞ (spectralChartLine x V) := by
  unfold spectralChartLine
  fun_prop

theorem spectralChartProjection_line {n : ℕ} (x : Fin n → ℝ) (V : ComplexMatrix n)
    (hV : V.IsHermitian) (t : ℝ) :
    spectralChartProjection (spectralChartLine x V t) =
      Matrix.diagonal (fun j => (x j : ℂ)) + t • V := by
  change spectralChartProjectionLinear n (_ + t • _) = _
  rw [map_add, map_smul, spectralChartProjectionLinear_apply,
    spectralChartProjectionLinear_apply,
    spectralChartProjection_coordinates V hV,
    spectralChartProjection_coordinates _ (by simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose])]

noncomputable def spectralChartLineEigenvalue {n : ℕ} (x : Fin n → ℝ)
    (V : ComplexMatrix n) (i : Fin n) (t : ℝ) : ℂ :=
  (spectralChartEigenvalue i (spectralChartLine x V t) : ℂ)

noncomputable def spectralChartLineEigenvector {n : ℕ} (x : Fin n → ℝ)
    (V : ComplexMatrix n) (i j : Fin n) (t : ℝ) : ℂ :=
  spectralChartEigenvector i j (spectralChartLine x V t)

theorem contDiffAt_spectralChartLineEigenvalue {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n) (i : Fin n) :
    ContDiffAt ℝ ∞ (spectralChartLineEigenvalue x V i) 0 := by
  have hb : ContDiffAt ℝ ∞ (spectralChartEigenvalue i) (spectralChartLine x V 0) := by
    rw [spectralChartLine_zero]
    exact contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i
  have hr : ContDiffAt ℝ ∞ (fun t => spectralChartEigenvalue i (spectralChartLine x V t)) 0 :=
    hb.comp 0 (contDiff_spectralChartLine x V).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hr

theorem contDiffAt_spectralChartLineEigenvector {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n) (i j : Fin n) :
    ContDiffAt ℝ ∞ (spectralChartLineEigenvector x V i j) 0 := by
  apply ContDiffAt.comp 0
    (by simpa only [spectralChartLine_zero] using contDiffAt_spectralChartEigenvector_real_diagonal x hx hs i j)
    (contDiff_spectralChartLine x V).contDiffAt

@[simp] theorem spectralChartLineEigenvalue_zero {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (V : ComplexMatrix n) (i : Fin n) :
    spectralChartLineEigenvalue x V i 0 = (x i : ℂ) := by
  simp [spectralChartLineEigenvalue, spectralChartEigenvalue_real_diagonal x hx]

@[simp] theorem spectralChartLineEigenvector_zero {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n) (i j : Fin n) :
    spectralChartLineEigenvector x V i j 0 = if j = i then 1 else 0 := by
  simp only [spectralChartLineEigenvector, spectralChartLine_zero, spectralChartEigenvector,
    spectralChartAdjugateColumn_real_diagonal x hx, if_true]
  by_cases hji : j = i
  · simp only [hji, ite_true]
    apply div_self
    simpa only [← Complex.ofReal_sub, ← Complex.ofReal_prod, Complex.ofReal_ne_zero] using
      rootProduct_derivative_ne_zero x hs i
  · simp [hji]

/-- The normalized component is identically one on a neighborhood of zero. -/
theorem spectralChartLineEigenvector_self_eventuallyEq {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x) (V : ComplexMatrix n) (i : Fin n) :
    spectralChartLineEigenvector x V i i =ᶠ[𝓝 0] (fun _ => 1) := by
  have hbase : ContDiffAt ℝ ∞ (spectralChartAdjugateColumn i i) (spectralChartLine x V 0) := by
    rw [spectralChartLine_zero]
    apply contDiffAt_spectralChartAdjugateColumn
    simpa only [spectralChartEigenvalue_real_diagonal x hx] using hs
  have hc := hbase.continuousAt.comp (contDiff_spectralChartLine x V).continuous.continuousAt
  have hn : spectralChartAdjugateColumn i i (spectralChartLine x V 0) ≠ 0 := by
    simpa only [spectralChartLine_zero, spectralChartAdjugateColumn_real_diagonal x hx,
      if_true, Complex.ofReal_ne_zero] using rootProduct_derivative_ne_zero x hs i
  have he : ∀ᶠ t in 𝓝 (0:ℝ), spectralChartAdjugateColumn i i (spectralChartLine x V t) ≠ 0 :=
    hc.eventually_ne hn
  exact he.mono fun t ht => spectralChartEigenvector_self i _ ht

/-- Eigenpair identity along the actual straight Hermitian perturbation. -/
theorem spectralChartLine_eigenpair {n : ℕ} (x : Fin n → ℝ)
    (V : ComplexMatrix n) (hV : V.IsHermitian) (i j : Fin n) (t : ℝ) :
    ∑ k, ((Matrix.diagonal (fun k => (x k : ℂ))) j k + (t : ℂ) * V j k) *
        spectralChartLineEigenvector x V i k t =
      spectralChartLineEigenvalue x V i t * spectralChartLineEigenvector x V i j t := by
  have hh := spectralChartEigenvector_eigenpair i j (spectralChartLine x V t)
  rw [spectralChartProjection_line x V hV] at hh
  simpa [spectralChartLineEigenvalue, spectralChartLineEigenvector, Complex.real_smul] using hh

end GLNSpde
