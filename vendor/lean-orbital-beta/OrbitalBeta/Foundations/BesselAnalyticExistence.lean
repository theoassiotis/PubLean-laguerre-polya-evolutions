module

public import OrbitalBeta.Foundations.DunklKernelPowerSeries
public import OrbitalBeta.Foundations.SymmetricDunklEigenfunction

/-! The existence component of the normalized symmetric Bessel eigenproblem:
an actually constructed entire analytic function, with ALL symmetric complex
polynomial equations interpreted through the actual integral Dunkl operators.
Uniqueness among arbitrary holomorphic symmetric eigenfunctions and the
orbital integral representation remain separate. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem exists_analytic_symmetric_dunkl_eigenfunction (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) :
    ∃ B : dunklKernelSpan κ hκ (fun e : Equiv.Perm σ => a ∘ e),
      AnalyticOnNhd ℂ (B : (σ → ℂ) → ℂ) Set.univ ∧
      (∀ (e : Equiv.Perm σ) (z : σ → ℂ), B.val (z ∘ e) = B.val z) ∧
      B.val 0 = 1 ∧
      ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
        dunklKernelSpanAction κ hκ (fun e : Equiv.Perm σ => a ∘ e) p B =
          aeval (fun i => (a i : ℂ)) p • B := by
  refine ⟨symmetricDunklSpanVector κ hκ a, ?_, ?_, ?_, ?_⟩
  · have he : (symmetricDunklSpanVector κ hκ a : (σ → ℂ) → ℂ) =
        symmetricDunklTaylorSum κ hκ a := funext (symmetricDunklSpanVector_apply κ hκ a)
    rw [he]
    exact analyticOnNhd_symmetricDunklTaylorSum κ hκ a
  · intro e z
    simp only [symmetricDunklSpanVector_apply]
    exact symmetricDunklTaylorSum_permutation_variables κ hκ e a z
  · simpa only [symmetricDunklSpanVector_apply] using
      symmetricDunklTaylorSum_zero_variables κ hκ a
  · exact dunklKernelSpanAction_symmetricDunklSpanVector κ hκ a

end OrbitalBeta.Foundations
