module

public import GLNSpde.Finite.MatrixGLSortedSpectrum
public import GLNSpde.Finite.MatrixGLSpectral
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Scalar implicit-function machinery for the simple Hermitian spectral
chart. The scalar inverse is constructed from the nonzero root derivative. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

/-- A smooth scalar equation with a simple root admits a smooth local root
chart and the exact local root uniqueness equivalence. -/
theorem exists_smooth_simple_root {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (F : E × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (a : E) (b c : ℝ)
    (hzero : F (a,b) = 0) (hd : HasDerivAt (fun t => F (a,t)) c b) (hc : c ≠ 0) :
    ∃ ψ : E → ℝ, ψ a = b ∧ ContDiffAt ℝ ∞ ψ a ∧
      (∀ᶠ q in 𝓝 (a,b), F q = 0 ↔ ψ q.1 = q.2) := by
  have hpart : HasFDerivAt (fun t => F (a,t))
      ((fderiv ℝ F (a,b)).comp (ContinuousLinearMap.inr ℝ E ℝ)) b := by
    exact (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right a b)
  have happ (t : ℝ) : (fderiv ℝ F (a,b) ∘L ContinuousLinearMap.inr ℝ E ℝ) t = c*t := by
    rw [hpart.unique hd.hasFDerivAt]
    simp [mul_comm]
  have hInv : (fderiv ℝ F (a,b) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext t
      simp [happ, smul_eq_mul, hc]
    · ext t
      simp [happ, smul_eq_mul, hc]
  let ψ := hF.contDiffAt.implicitFunction (by simp : (∞ : ℕ∞ω) ≠ 0) hInv
  refine ⟨ψ, hF.contDiffAt.implicitFunction_apply_self _ hInv,
    hF.contDiffAt.contDiffAt_implicitFunction _ hInv, ?_⟩
  simpa only [hzero] using hF.contDiffAt.eventually_apply_eq_iff_implicitFunction
    (by simp : (∞ : ℕ∞ω) ≠ 0) hInv

/-- A finite real-root product has the expected simple-root derivative. -/
theorem hasDerivAt_rootProduct {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => ∏ j, (t-x j)) (∏ j ∈ Finset.univ.erase i, (x i-x j)) (x i) := by
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun j _ => (hasDerivAt_id (x i)).sub_const (x j))
  convert hh using 1 <;> simp only [id_eq, smul_eq_mul, mul_one]
  symm
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
    exact sub_self _
  · simp

/-- Injectivity of a finite eigenvalue row makes each root simple. -/
theorem rootProduct_derivative_ne_zero {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (x i-x j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm)

end GLNSpde
