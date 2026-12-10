module

public import OrbitalBeta.Foundations.SymmetricDunklComplexSpectralKernel
public import OrbitalBeta.Foundations.DunklWordEigenCombinations

/-! Pointwise realization of the normalized symmetric polynomial eigenproblem.
P(D) is the explicit actual finite sum of ordered compositions defined in
DunklWordAction, and is compared with the genuine analytic-germ action. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MvPolynomial Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem dunklAnalyticPolynomial_symmetricDunklComplexSpectralKernel
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (p : MvPolynomial σ ℂ)
    (hp : p.IsSymmetric) (z : σ → ℂ) :
    dunklAnalyticPolynomial κ p (symmetricDunklComplexSpectralKernel κ hκ a) z =
      eval a p*symmetricDunklComplexSpectralKernel κ hκ a z := by
  let F := fun e : Equiv.Perm σ => dunklComplexSpectralKernel κ hκ (a ∘ e)
  let c : ℂ := (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹
  have hC (e : Equiv.Perm σ) : ContDiff ℂ 1 (F e) :=
    (analyticOnNhd_dunklComplexSpectralKernel κ hκ (a ∘ e)).contDiff
  have hfun : (fun w : σ → ℂ => ∑ e : Equiv.Perm σ, c*F e w) =
      symmetricDunklComplexSpectralKernel κ hκ a := by
    funext w
    simp only [symmetricDunklComplexSpectralKernel, c, F, Finset.mul_sum]
  have heval (e : Equiv.Perm σ) : eval (a ∘ e) p = eval a p := by
    have h := eval_rename e a p
    rw [hp e] at h
    exact h.symm
  have h := dunklAnalyticPolynomial_finset_eigenCombination κ Finset.univ F
    (fun e => a ∘ e) (fun _ => c)
    (fun e _ => (hC e).differentiable one_ne_zero)
    (fun e _ => (hC e).continuous_fderiv one_ne_zero)
    (fun e _ i w => dunklAnalytic_dunklComplexSpectralKernel κ hκ (a ∘ e) i w) p z
  rw [hfun] at h
  refine h.trans ?_
  simp_rw [heval]
  simp only [symmetricDunklComplexSpectralKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [c,F]
  ring

theorem symmetricDunklComplexSpectralKernel_unique_pointwise
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (f : (σ → ℂ) → ℂ)
    (hf : AnalyticOnNhd ℂ f univ)
    (hfs : ∀ (e : Equiv.Perm σ) z, f (z ∘ e) = f z) (hf0 : f 0 = 1)
    (hP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric → ∀ z,
      dunklAnalyticPolynomial κ p f z = eval a p*f z) :
    f = symmetricDunklComplexSpectralKernel κ hκ a := by
  apply analytic_symmetric_eigenfunctions_eq κ hκ a f _ hf
    (analyticOnNhd_symmetricDunklComplexSpectralKernel κ hκ a) hfs
    (symmetricDunklComplexSpectralKernel_permutation_variables κ hκ a) hf0
    (symmetricDunklComplexSpectralKernel_zero κ hκ a)
  · intro p hp
    exact (dunklAnalyticPolynomial_eventuallyEq_iff κ p (hf 0 (mem_univ _)) (eval a p)).mp
      (Eventually.of_forall (hP p hp))
  · exact analyticDunklGermAction_symmetricDunklComplexSpectralKernelGerm κ hκ a

theorem existsUnique_normalized_symmetric_dunkl_pointwise_eigenfunction
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    ∃! f : (σ → ℂ) → ℂ,
      AnalyticOnNhd ℂ f univ ∧ (∀ (e : Equiv.Perm σ) z, f (z ∘ e) = f z) ∧
        f 0 = 1 ∧ ∀ p : MvPolynomial σ ℂ, p.IsSymmetric → ∀ z,
          dunklAnalyticPolynomial κ p f z = eval a p*f z := by
  refine ⟨symmetricDunklComplexSpectralKernel κ hκ a,
    ⟨analyticOnNhd_symmetricDunklComplexSpectralKernel κ hκ a,
      symmetricDunklComplexSpectralKernel_permutation_variables κ hκ a,
      symmetricDunklComplexSpectralKernel_zero κ hκ a,
      dunklAnalyticPolynomial_symmetricDunklComplexSpectralKernel κ hκ a⟩, ?_⟩
  rintro f ⟨hf,hfs,hf0,hP⟩
  exact symmetricDunklComplexSpectralKernel_unique_pointwise κ hκ a f hf hfs hf0 hP

end OrbitalBeta.Foundations
