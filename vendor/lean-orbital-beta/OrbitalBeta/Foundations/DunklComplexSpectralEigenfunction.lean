module

public import OrbitalBeta.Foundations.DunklComplexSpectralKernel
public import OrbitalBeta.Foundations.AnalyticDunklGermAlgebra
public import OrbitalBeta.Foundations.DunklAnalyticEigenContinuation

/-! The actual constructed entire joint kernel for arbitrary complex spectra
satisfies the genuine polynomial germ action and all-point integral Dunkl
eigen-equations, including every collision. -/
@[expose] public section
noncomputable section
open Filter MvPolynomial Set
open scoped Topology
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Actual canonical jets identify each descended Dunkl derivative of the
complex-spectrum kernel germ with its displayed spectral scalar multiple. -/
theorem analyticDunklGerm_dunklComplexSpectralKernelGerm (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℂ) (i : σ) :
    analyticDunklGerm κ i (dunklComplexSpectralKernelGerm κ hκ a) =
      a i • dunklComplexSpectralKernelGerm κ hκ a := by
  apply analyticGermCoefficients_injective
  funext n
  simp only [analyticGermCoefficients_analyticDunklGerm, analyticGermCoefficients_smul,
    analyticGermCoefficients_dunklComplexSpectralKernelGerm, Pi.smul_apply,
    dunklPolynomial_dunklComplexSpectralTaylor]

/-- EVERY complex polynomial acts on the actual complex-spectrum kernel germ
by evaluation at its arbitrary complex spectrum. -/
theorem analyticDunklGermAction_dunklComplexSpectralKernelGerm
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (p : MvPolynomial σ ℂ) :
    analyticDunklGermAction κ p (dunklComplexSpectralKernelGerm κ hκ a) =
      eval a p • dunklComplexSpectralKernelGerm κ hκ a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p i hp =>
    rw [analyticDunklGermAction_mul_apply, analyticDunklGermAction_X_apply,
      analyticDunklGerm_dunklComplexSpectralKernelGerm, map_smul, hp]
    simp only [map_mul, eval_X, smul_smul]
    congr 1
    exact mul_comm _ _

/-- The ACTUAL global integral Dunkl equation for every complex spectrum and
point. Genuine constructed analyticity plus the proved germ equation supply
scalar-line continuation, followed by continuity at collisions. -/
theorem dunklAnalytic_dunklComplexSpectralKernel (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℂ) (i : σ) (z : σ → ℂ) :
    dunklAnalytic κ i (dunklComplexSpectralKernel κ hκ a) z =
      a i * dunklComplexSpectralKernel κ hκ a z := by
  apply dunklAnalytic_eigenfunction_of_germ κ i (dunklComplexSpectralKernel κ hκ a)
    (analyticOnNhd_dunklComplexSpectralKernel κ hκ a) (a i) _ z
  have h := congrArg
    (fun g : analyticGermSubmodule (σ := σ) => (g : Germ (𝓝 (0 : σ → ℂ)) ℂ))
    (analyticDunklGerm_dunklComplexSpectralKernelGerm κ hκ a i)
  exact Germ.coe_eq.mp h

end OrbitalBeta.Foundations
