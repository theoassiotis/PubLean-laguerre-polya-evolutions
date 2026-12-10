module

public import OrbitalBeta.Foundations.MultilinearDiagonalPolynomial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Actual homogeneous polynomial coefficients extracted from genuine complex
multilinear power-series data. AnalyticAt is an explicit premise, not inferred
from multivariable differentiability. Uniqueness concerns the extracted
polynomial diagonals; the multilinear forms need not themselves be symmetric. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- Each formal multilinear coefficient gives its actual diagonal polynomial.
This definition itself asserts no convergence for an arbitrary formal series. -/
def analyticPolynomialCoefficients (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ)
    (n : ℕ) : MvPolynomial σ ℂ := multilinearDiagonalPolynomial (p n)

theorem analyticPolynomialCoefficients_isHomogeneous
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) :
    (analyticPolynomialCoefficients p n).IsHomogeneous n :=
  multilinearDiagonalPolynomial_isHomogeneous (p n)

theorem eval_analyticPolynomialCoefficients
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) (z : σ → ℂ) :
    eval z (analyticPolynomialCoefficients p n) = p n (fun _ => z) :=
  eval_multilinearDiagonalPolynomial (p n) z

/-- Actual series data on its original ENNReal-radius ball yields the actual
homogeneous polynomial sum, including its value at the center. -/
theorem hasSum_analyticPolynomialCoefficients_of_onBall
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p (0 : σ → ℂ) r) {z : σ → ℂ}
    (hz : z ∈ Metric.eball (0 : σ → ℂ) r) :
    HasSum (fun n => eval z (analyticPolynomialCoefficients p n)) (f z) := by
  simpa only [eval_analyticPolynomialCoefficients, sub_zero] using hf.hasSum_sub hz

theorem hasSum_analyticPolynomialCoefficients_of_enorm_lt
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p (0 : σ → ℂ) r) {z : σ → ℂ} (hz : ‖z‖ₑ < r) :
    HasSum (fun n => eval z (analyticPolynomialCoefficients p n)) (f z) := by
  apply hasSum_analyticPolynomialCoefficients_of_onBall hf
  simpa only [Metric.mem_eball, edist_eq_enorm_sub, sub_zero] using hz

/-- Analytic-at-zero data supplies an actual positive radius and actual
homogeneous polynomial family summing to the original function on that ball. -/
theorem exists_homogeneous_polynomial_expansion_of_analyticAt
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f (0 : σ → ℂ)) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∃ q : ℕ → MvPolynomial σ ℂ,
      (∀ n, (q n).IsHomogeneous n) ∧
        ∀ z : σ → ℂ, ‖z‖ₑ < r → HasSum (fun n => eval z (q n)) (f z) := by
  obtain ⟨p, r, hp⟩ := hf
  exact ⟨r, hp.r_pos, analyticPolynomialCoefficients p,
    analyticPolynomialCoefficients_isHomogeneous p,
    fun _ hz => hasSum_analyticPolynomialCoefficients_of_enorm_lt hp hz⟩

/-- Genuine power-series expansions of the same function have the SAME
homogeneous polynomial coefficients. No equality of nonsymmetric multilinear
representatives is asserted. -/
theorem analyticPolynomialCoefficients_eq_of_hasFPowerSeriesAt
    {f : (σ → ℂ) → ℂ} {p q : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ))
    (hq : HasFPowerSeriesAt f q (0 : σ → ℂ)) :
    analyticPolynomialCoefficients p = analyticPolynomialCoefficients q := by
  have hz : HasFPowerSeriesAt (0 : (σ → ℂ) → ℂ) (p-q) (0 : σ → ℂ) := by
    simpa only [sub_self] using hp.sub hq
  funext n
  apply MvPolynomial.funext
  intro z
  rw [eval_analyticPolynomialCoefficients, eval_analyticPolynomialCoefficients]
  apply sub_eq_zero.mp
  simpa only [FormalMultilinearSeries.sub_apply, sub_apply] using hz.apply_eq_zero n z

/-- The extracted polynomial family depends only on the analytic germ. -/
theorem analyticPolynomialCoefficients_eq_of_eventuallyEq
    {f g : (σ → ℂ) → ℂ} {p q : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ))
    (hq : HasFPowerSeriesAt g q (0 : σ → ℂ))
    (hfg : f =ᶠ[𝓝 (0 : σ → ℂ)] g) :
    analyticPolynomialCoefficients p = analyticPolynomialCoefficients q :=
  analyticPolynomialCoefficients_eq_of_hasFPowerSeriesAt (hp.congr hfg) hq

end OrbitalBeta.Foundations
