module

public import OrbitalBeta.Foundations.AnalyticPolynomialExpansion
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Coordinate renaming of actual multilinear analytic expansions, and
symmetry of their extracted polynomial coefficients. Analytic series data
and invariance of the function germ are actual explicit hypotheses. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- The actual continuous complex linear coordinate pullback. A map r:σ→τ
sends a τ-vector z to the σ-vector z∘r. -/
def analyticCoordinateRenameCLM (r : σ → τ) : (τ → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (r i))

omit [Fintype σ] [Fintype τ] in
@[simp] theorem analyticCoordinateRenameCLM_apply (r : σ → τ) (z : τ → ℂ) :
    analyticCoordinateRenameCLM r z = z ∘ r := rfl

/-- Extracting polynomial diagonals after actual coordinate pullback gives
exactly polynomial variable renaming, with the same orientation r. -/
theorem analyticPolynomialCoefficients_comp_coordinateRename
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (r : σ → τ) (n : ℕ) :
    analyticPolynomialCoefficients (p.compContinuousLinearMap (analyticCoordinateRenameCLM r)) n =
      rename r (analyticPolynomialCoefficients p n) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_analyticPolynomialCoefficients, eval_rename, eval_analyticPolynomialCoefficients]
  rfl

/-- Invariance of the actual analytic germ under one coordinate permutation
forces the same permutation invariance of each extracted polynomial. -/
theorem analyticPolynomialCoefficients_rename_eq_of_invariant_germ
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ)) (e : Equiv.Perm σ)
    (he : (fun z : σ → ℂ => f (z ∘ e)) =ᶠ[𝓝 (0 : σ → ℂ)] f) (n : ℕ) :
    rename e (analyticPolynomialCoefficients p n) = analyticPolynomialCoefficients p n := by
  let u := analyticCoordinateRenameCLM (e : σ → σ)
  have hbase : HasFPowerSeriesAt f p (u (0 : σ → ℂ)) := by
    simpa only [map_zero] using hp
  have hcomp : HasFPowerSeriesAt (f ∘ u) (p.compContinuousLinearMap u) (0 : σ → ℂ) :=
    hbase.compContinuousLinearMap
  have he' : (f ∘ u) =ᶠ[𝓝 (0 : σ → ℂ)] f := by
    simpa only [u, Function.comp_def, analyticCoordinateRenameCLM_apply] using he
  have hcoeff := analyticPolynomialCoefficients_eq_of_eventuallyEq hcomp hp he'
  simpa only [u, analyticPolynomialCoefficients_comp_coordinateRename] using congrFun hcoeff n

/-- Every actual polynomial coefficient of a permutation-invariant analytic
germ is symmetric. The analytic series is a genuine HasFPowerSeriesAt input;
no symmetry of its multilinear representatives is assumed. -/
theorem analyticPolynomialCoefficients_isSymmetric_of_invariant_germ
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ))
    (hsymm : ∀ e : Equiv.Perm σ,
      (fun z : σ → ℂ => f (z ∘ e)) =ᶠ[𝓝 (0 : σ → ℂ)] f) (n : ℕ) :
    (analyticPolynomialCoefficients p n).IsSymmetric :=
  fun e => analyticPolynomialCoefficients_rename_eq_of_invariant_germ hp e (hsymm e) n

/-- Global permutation invariance supplies the germ hypothesis directly. -/
theorem analyticPolynomialCoefficients_isSymmetric_of_invariant
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ))
    (hsymm : ∀ (e : Equiv.Perm σ) (z : σ → ℂ), f (z ∘ e) = f z) (n : ℕ) :
    (analyticPolynomialCoefficients p n).IsSymmetric :=
  analyticPolynomialCoefficients_isSymmetric_of_invariant_germ hp
    (fun e => Filter.Eventually.of_forall (hsymm e)) n

/-- A permutation-invariant analytic germ has a genuine local expansion by
symmetric homogeneous polynomials, on an actual positive radius. -/
theorem exists_symmetric_homogeneous_polynomial_expansion_of_analyticAt
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f (0 : σ → ℂ))
    (hsymm : ∀ e : Equiv.Perm σ,
      (fun z : σ → ℂ => f (z ∘ e)) =ᶠ[𝓝 (0 : σ → ℂ)] f) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∃ q : ℕ → MvPolynomial σ ℂ,
      (∀ n, (q n).IsHomogeneous n) ∧ (∀ n, (q n).IsSymmetric) ∧
        ∀ z : σ → ℂ, ‖z‖ₑ < r → HasSum (fun n => eval z (q n)) (f z) := by
  obtain ⟨p, r, hp⟩ := hf
  refine ⟨r, hp.r_pos, analyticPolynomialCoefficients p,
    analyticPolynomialCoefficients_isHomogeneous p, ?_, ?_⟩
  · exact analyticPolynomialCoefficients_isSymmetric_of_invariant_germ hp.hasFPowerSeriesAt hsymm
  · exact fun _ hz => hasSum_analyticPolynomialCoefficients_of_enorm_lt hp hz

end OrbitalBeta.Foundations
