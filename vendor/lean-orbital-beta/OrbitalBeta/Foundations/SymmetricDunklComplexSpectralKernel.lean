module

public import OrbitalBeta.Foundations.DunklComplexSpectralCovariance
public import OrbitalBeta.Foundations.DunklComplexSpectralEigenfunction
public import OrbitalBeta.Foundations.SymmetricAnalyticGermUniqueness

/-! An explicit normalized entire symmetric kernel for arbitrary complex
spectra. Existence and uniqueness use the actual polynomial action on all
analytic germs; this file makes no orbital integral representation claim. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MvPolynomial Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def symmetricDunklComplexSpectralKernel (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℂ) (z : σ → ℂ) : ℂ :=
  (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ *
    ∑ e : Equiv.Perm σ, dunklComplexSpectralKernel κ hκ (a ∘ e) z

theorem analyticOnNhd_symmetricDunklComplexSpectralKernel
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    AnalyticOnNhd ℂ (symmetricDunklComplexSpectralKernel κ hκ a) univ := by
  intro z _
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_sum
    (fun e _ => analyticOnNhd_dunklComplexSpectralKernel κ hκ (a ∘ e) z (mem_univ _)))

@[simp] theorem symmetricDunklComplexSpectralKernel_zero
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    symmetricDunklComplexSpectralKernel κ hκ a 0 = 1 := by
  have hc : (Fintype.card (Equiv.Perm σ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [symmetricDunklComplexSpectralKernel, hc]

theorem symmetricDunklComplexSpectralKernel_eq_average_variables
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (z : σ → ℂ) :
    symmetricDunklComplexSpectralKernel κ hκ a z =
      (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ *
        ∑ e : Equiv.Perm σ, dunklComplexSpectralKernel κ hκ a (z ∘ e) := by
  unfold symmetricDunklComplexSpectralKernel
  refine congrArg (fun w : ℂ => (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ * w) ?_
  have he (e : Equiv.Perm σ) : dunklComplexSpectralKernel κ hκ (a ∘ e) z =
      dunklComplexSpectralKernel κ hκ a (z ∘ e.symm) := by
    simpa only [Equiv.symm_symm] using dunklComplexSpectralKernel_permutation κ hκ e.symm a z
  simp_rw [he]
  let E : Equiv.Perm (Equiv.Perm σ) :=
    ⟨Equiv.symm,Equiv.symm,Equiv.symm_symm,Equiv.symm_symm⟩
  exact Equiv.sum_comp E (fun e => dunklComplexSpectralKernel κ hκ a (z ∘ e))

theorem symmetricDunklComplexSpectralKernel_permutation_variables
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (e : Equiv.Perm σ) (z : σ → ℂ) :
    symmetricDunklComplexSpectralKernel κ hκ a (z ∘ e) =
      symmetricDunklComplexSpectralKernel κ hκ a z := by
  rw [symmetricDunklComplexSpectralKernel_eq_average_variables,
    symmetricDunklComplexSpectralKernel_eq_average_variables]
  congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc] using
    Equiv.sum_comp (Equiv.mulLeft e) (fun r => dunklComplexSpectralKernel κ hκ a (z ∘ r))

theorem symmetricDunklComplexSpectralKernel_permutation_spectrum
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (e : Equiv.Perm σ) (z : σ → ℂ) :
    symmetricDunklComplexSpectralKernel κ hκ (a ∘ e) z =
      symmetricDunklComplexSpectralKernel κ hκ a z := by
  unfold symmetricDunklComplexSpectralKernel
  refine congrArg (fun w : ℂ => (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ * w) ?_
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc] using
    Equiv.sum_comp (Equiv.mulLeft e) (fun r => dunklComplexSpectralKernel κ hκ (a ∘ r) z)

theorem symmetricDunklComplexSpectralKernel_eval_swap
    (κ : ℝ) (hκ : 0 ≤ κ) (a z : σ → ℂ) :
    symmetricDunklComplexSpectralKernel κ hκ a z =
      symmetricDunklComplexSpectralKernel κ hκ z a := by
  rw [symmetricDunklComplexSpectralKernel_eq_average_variables κ hκ z]
  unfold symmetricDunklComplexSpectralKernel
  refine congrArg (fun w : ℂ => (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ * w) ?_
  apply Finset.sum_congr rfl
  intro e _
  exact dunklComplexSpectralKernel_eval_swap κ hκ (a ∘ e) z

theorem analyticOnNhd_symmetricDunklComplexSpectralKernel_spectrum
    (κ : ℝ) (hκ : 0 ≤ κ) (z : σ → ℂ) :
    AnalyticOnNhd ℂ (fun a : σ → ℂ => symmetricDunklComplexSpectralKernel κ hκ a z) univ := by
  have he : (fun a : σ → ℂ => symmetricDunklComplexSpectralKernel κ hκ a z) =
      symmetricDunklComplexSpectralKernel κ hκ z :=
    funext (fun a => symmetricDunklComplexSpectralKernel_eval_swap κ hκ a z)
  rw [he]
  exact analyticOnNhd_symmetricDunklComplexSpectralKernel κ hκ z

theorem symmetricDunklComplexSpectralKernel_of_real
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    symmetricDunklComplexSpectralKernel κ hκ (fun i => (a i : ℂ)) =
      symmetricDunklTaylorSum κ hκ a := by
  funext z
  simp only [symmetricDunklComplexSpectralKernel, symmetricDunklTaylorSum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact congrFun (dunklComplexSpectralKernel_of_real κ hκ (a ∘ e)) z

def symmetricDunklComplexSpectralKernelGerm (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    analyticGermSubmodule (σ := σ) :=
  analyticGermOfFunction (analyticOnNhd_symmetricDunklComplexSpectralKernel κ hκ a 0 (mem_univ _))

theorem symmetricDunklComplexSpectralKernelGerm_eq_average
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    symmetricDunklComplexSpectralKernelGerm κ hκ a =
      (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ •
        ∑ e : Equiv.Perm σ, dunklComplexSpectralKernelGerm κ hκ (a ∘ e) := by
  apply Subtype.ext
  change ((symmetricDunklComplexSpectralKernel κ hκ a : (σ → ℂ) → ℂ) :
    Germ (𝓝 (0 : σ → ℂ)) ℂ) = _
  simp only [Submodule.coe_smul, Submodule.coe_sum, coe_dunklComplexSpectralKernelGerm]
  have hsum : (((∑ e : Equiv.Perm σ, dunklComplexSpectralKernel κ hκ (a ∘ e)) :
      (σ → ℂ) → ℂ) : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      ∑ e : Equiv.Perm σ, (dunklComplexSpectralKernel κ hκ (a ∘ e) :
        Germ (𝓝 (0 : σ → ℂ)) ℂ) := map_sum (Germ.coeAddHom (𝓝 (0 : σ → ℂ))) _ _
  rw [← hsum, ← Germ.coe_smul]
  congr 1
  funext z
  simp [symmetricDunklComplexSpectralKernel, smul_eq_mul]

theorem analyticDunklGermAction_symmetricDunklComplexSpectralKernelGerm
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (p : MvPolynomial σ ℂ) (hp : p.IsSymmetric) :
    analyticDunklGermAction κ p (symmetricDunklComplexSpectralKernelGerm κ hκ a) =
      eval a p • symmetricDunklComplexSpectralKernelGerm κ hκ a := by
  have he (e : Equiv.Perm σ) : eval (a ∘ e) p = eval a p := by
    have h := eval_rename e a p
    rw [hp e] at h
    exact h.symm
  rw [symmetricDunklComplexSpectralKernelGerm_eq_average, map_smul, map_sum]
  simp_rw [analyticDunklGermAction_dunklComplexSpectralKernelGerm, he]
  rw [← Finset.smul_sum]
  simp only [smul_smul]
  congr 1
  exact mul_comm _ _

theorem existsUnique_analytic_symmetric_dunkl_germ_eigenfunction
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) :
    ∃! f : (σ → ℂ) → ℂ, ∃ hf : AnalyticOnNhd ℂ f univ,
      (∀ (e : Equiv.Perm σ) z, f (z ∘ e) = f z) ∧ f 0 = 1 ∧
        ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
          analyticDunklGermAction κ p (analyticGermOfFunction (hf 0 (mem_univ _))) =
            eval a p • analyticGermOfFunction (hf 0 (mem_univ _)) := by
  refine ⟨symmetricDunklComplexSpectralKernel κ hκ a, ?_, ?_⟩
  · refine ⟨analyticOnNhd_symmetricDunklComplexSpectralKernel κ hκ a, ?_, ?_, ?_⟩
    · exact symmetricDunklComplexSpectralKernel_permutation_variables κ hκ a
    · exact symmetricDunklComplexSpectralKernel_zero κ hκ a
    · exact analyticDunklGermAction_symmetricDunklComplexSpectralKernelGerm κ hκ a
  · rintro f ⟨hf,hfs,hf0,hfP⟩
    exact analytic_symmetric_eigenfunctions_eq κ hκ a f _ hf
      (analyticOnNhd_symmetricDunklComplexSpectralKernel κ hκ a) hfs
      (symmetricDunklComplexSpectralKernel_permutation_variables κ hκ a) hf0
      (symmetricDunklComplexSpectralKernel_zero κ hκ a) hfP
      (analyticDunklGermAction_symmetricDunklComplexSpectralKernelGerm κ hκ a)

end OrbitalBeta.Foundations
