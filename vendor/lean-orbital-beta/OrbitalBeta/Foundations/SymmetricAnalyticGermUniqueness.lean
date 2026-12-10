module

public import OrbitalBeta.Foundations.AnalyticDunklGermJets
public import OrbitalBeta.Foundations.SymmetricDunklComplexCharacterization
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Uniqueness for the actual symmetric-polynomial analytic-germ eigenproblem
at arbitrary complex spectral parameters and nonnegative real coupling. -/
@[expose] public section
noncomputable section
open Filter MvPolynomial Set
open scoped Topology
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem analyticGerm_eq_of_symmetric_eigenproblem (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℂ) (g h : analyticGermSubmodule (σ := σ))
    (hg0 : analyticGermValue g = 1) (hh0 : analyticGermValue h = 1)
    (hgs : ∀ n, (analyticGermCoefficients g n).IsSymmetric)
    (hhs : ∀ n, (analyticGermCoefficients h n).IsSymmetric)
    (hgP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
      analyticDunklGermAction κ p g = eval a p • g)
    (hhP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
      analyticDunklGermAction κ p h = eval a p • h) : g = h := by
  apply analyticGermCoefficients_injective
  funext n
  apply eq_of_symmetric_complex_dunklPairing κ hκ n
    (analyticGermCoefficients g n) (analyticGermCoefficients h n)
    (analyticGermCoefficients_isHomogeneous g n) (hgs n)
    (analyticGermCoefficients_isHomogeneous h n) (hhs n)
  intro p hp hps
  rw [← analyticGermValue_action_homogeneous κ n p hp,
    ← analyticGermValue_action_homogeneous κ n p hp, hgP p hps, hhP p hps,
    map_smul, map_smul, hg0, hh0]

theorem analytic_symmetric_eigenfunctions_eq (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ)
    (f g : (σ → ℂ) → ℂ)
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hfs : ∀ (e : Equiv.Perm σ) z, f (z ∘ e) = f z)
    (hgs : ∀ (e : Equiv.Perm σ) z, g (z ∘ e) = g z)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hfP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
      analyticDunklGermAction κ p (analyticGermOfFunction (hf 0 (mem_univ _))) =
        eval a p • analyticGermOfFunction (hf 0 (mem_univ _)))
    (hgP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
      analyticDunklGermAction κ p (analyticGermOfFunction (hg 0 (mem_univ _))) =
        eval a p • analyticGermOfFunction (hg 0 (mem_univ _))) : f = g := by
  have heq := analyticGerm_eq_of_symmetric_eigenproblem κ hκ a
    (analyticGermOfFunction (hf 0 (mem_univ _)))
    (analyticGermOfFunction (hg 0 (mem_univ _))) hf0 hg0
    (fun n => analyticGermCoefficients_ofFunction_isSymmetric (hf 0 (mem_univ _))
      (fun e => Eventually.of_forall (hfs e)) n)
    (fun n => analyticGermCoefficients_ofFunction_isSymmetric (hg 0 (mem_univ _))
      (fun e => Eventually.of_forall (hgs e)) n) hfP hgP
  apply hf.eq_of_eventuallyEq hg
  exact Germ.coe_eq.mp (congrArg Subtype.val heq)

end OrbitalBeta.Foundations
