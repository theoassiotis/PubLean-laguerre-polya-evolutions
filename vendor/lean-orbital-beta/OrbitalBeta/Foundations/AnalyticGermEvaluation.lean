module

public import OrbitalBeta.Foundations.AnalyticGermCoefficients
public import OrbitalBeta.Foundations.AnalyticPolynomialSymmetry

/-! Evaluation at zero and permutation symmetry of the canonical polynomial
coefficients of actual analytic germs. Every coefficient comparison uses a
genuine representative power-series expansion. -/
@[expose] public section
noncomputable section
open Filter MvPolynomial
open scoped Topology
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- Actual germ evaluation is evaluation of its degree-zero polynomial. -/
theorem analyticGermValue_eq_eval_zero (g : analyticGermSubmodule (σ := σ)) :
    analyticGermValue g = eval (0 : σ → ℂ) (analyticGermCoefficients g 0) := by
  obtain ⟨f,p,hp,hg,hq⟩ := analyticGermCoefficients_spec g
  have hval : analyticGermValue g = f 0 := by
    have heq : analyticGermOfFunction hp.analyticAt = g := Subtype.ext hg
    rw [← heq, analyticGermValue_ofFunction]
  rw [← hq, eval_analyticPolynomialCoefficients]
  exact hval.trans (hp.coeff_zero (fun _ => (0 : σ → ℂ))).symm

/-- Actual evaluation at zero equals the constant coefficient of the
canonical degree-zero Taylor polynomial. -/
theorem analyticGermValue_eq_coeff_zero (g : analyticGermSubmodule (σ := σ)) :
    analyticGermValue g = (analyticGermCoefficients g 0).coeff 0 := by
  simpa only [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using
    analyticGermValue_eq_eval_zero g

/-- The full degree-zero canonical polynomial is the constant germ value. -/
theorem analyticGermCoefficients_zero_eq_C_value (g : analyticGermSubmodule (σ := σ)) :
    analyticGermCoefficients g 0 = C (analyticGermValue g) := by
  have hdeg : (analyticGermCoefficients g 0).totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (analyticGermCoefficients_isHomogeneous g 0).totalDegree_le
  rw [analyticGermValue_eq_coeff_zero]
  exact totalDegree_eq_zero_iff_eq_C.mp hdeg

/-- An actual analytic representative with permutation-invariant germ gives
symmetric canonical coefficient polynomials for the displayed germ. -/
theorem analyticGermCoefficients_isSymmetric_of_invariant_representative
    (g : analyticGermSubmodule (σ := σ)) {f : (σ → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f (0 : σ → ℂ))
    (hg : (f : Germ (𝓝 (0 : σ → ℂ)) ℂ) = g.val)
    (hsymm : ∀ e : Equiv.Perm σ,
      (fun z : σ → ℂ => f (z ∘ e)) =ᶠ[𝓝 (0 : σ → ℂ)] f) (n : ℕ) :
    (analyticGermCoefficients g n).IsSymmetric := by
  obtain ⟨p,hp⟩ := hf
  rw [analyticGermCoefficients_eq_of_hasFPowerSeriesAt g hp hg]
  exact analyticPolynomialCoefficients_isSymmetric_of_invariant_germ hp hsymm n

/-- Canonical coefficients of a genuinely analytic, germ-symmetric unknown
function are symmetric, without any global differentiability assumption. -/
theorem analyticGermCoefficients_ofFunction_isSymmetric
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f (0 : σ → ℂ))
    (hsymm : ∀ e : Equiv.Perm σ,
      (fun z : σ → ℂ => f (z ∘ e)) =ᶠ[𝓝 (0 : σ → ℂ)] f) (n : ℕ) :
    (analyticGermCoefficients (analyticGermOfFunction hf) n).IsSymmetric :=
  analyticGermCoefficients_isSymmetric_of_invariant_representative _ hf rfl hsymm n

end OrbitalBeta.Foundations
