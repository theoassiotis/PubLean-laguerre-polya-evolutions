module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! The actual complex differential of a real-coefficient multivariate
polynomial, on the existing finite Pi Banach space. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def complexPolynomialDifferential (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    (σ → ℂ) →L[ℂ] ℂ :=
  ∑ i : σ, (aeval z (pderiv i p)) • ContinuousLinearMap.proj (R := ℂ) i

omit [DecidableEq σ] in
theorem complexPolynomialDifferential_apply (p : MvPolynomial σ ℝ)
    (z w : σ → ℂ) : complexPolynomialDifferential p z w =
      ∑ i : σ, (aeval z (pderiv i p)) * w i := by
  simp [complexPolynomialDifferential]

theorem hasFDerivAt_complexPolynomial (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    HasFDerivAt (fun w : σ → ℂ => aeval w p) (complexPolynomialDifferential p z) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hz : complexPolynomialDifferential (C c) z = 0 := by
      ext w
      simp [complexPolynomialDifferential_apply]
    rw [hz]
    simpa only [aeval_C] using
      (hasFDerivAt_const (𝕜 := ℂ) (x := z) (algebraMap ℝ ℂ c))
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext w; exact map_add (aeval w) p q
    · ext w
      simp only [complexPolynomialDifferential_apply, add_apply,
        map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hdX (i : σ) : (aeval z) (pderiv i (X j : MvPolynomial σ ℝ)) =
        if j = i then 1 else 0 := by
      by_cases h : j = i
      · subst j; simp
      · simp [pderiv_X, h]
    have hj : HasFDerivAt (fun w : σ → ℂ => w j) (ContinuousLinearMap.proj j) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) j).hasFDerivAt
    convert hp.mul hj using 1
    · funext w; simp
    · ext w
      simp only [complexPolynomialDifferential_apply, add_apply,
        smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
        pderiv_mul, map_add, map_mul, aeval_X]
      simp_rw [hdX]
      simp only [add_mul, Finset.sum_add_distrib]
      have hs : (∑ x : σ, ((aeval z) p * (if j = x then 1 else 0)) * w x) =
          (aeval z) p * w j := by simp [mul_ite, ite_mul]
      rw [hs]
      have hsum : (∑ x : σ, (aeval z) ((pderiv x) p) * z j * w x) =
          z j * ∑ x : σ, (aeval z) ((pderiv x) p) * w x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum]
      ring

theorem differentiable_complexPolynomial (p : MvPolynomial σ ℝ) :
    Differentiable ℂ (fun z : σ → ℂ => aeval z p) :=
  fun z => (hasFDerivAt_complexPolynomial p z).differentiableAt

omit [DecidableEq σ] in
theorem norm_complexPolynomialDifferential_le (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    ‖complexPolynomialDifferential p z‖ ≤ ∑ i : σ, ‖aeval z (pderiv i p)‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hproj : ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm w i
  exact (norm_smul_le _ _).trans (by
    simpa using mul_le_mul_of_nonneg_left hproj
      (norm_nonneg (aeval z (pderiv i p))))

end OrbitalBeta.Foundations
