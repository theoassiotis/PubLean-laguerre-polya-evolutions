module

public import OrbitalBeta.Foundations.DunklTaylorAnalytic
public import OrbitalBeta.Foundations.DunklTaylorSumProperties
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual finite permutation average of the constructed entire Dunkl Taylor
sum. This is a source Bessel candidate only. No identification with a unique
normalized symmetric-polynomial eigenfunction or an orbital transform is made. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Actual normalized finite permutation average. The identity permutation
ensures the normalizing cardinal is nonzero, including empty variable types. -/
def symmetricDunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) : ℂ :=
  (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ *
    ∑ e : Equiv.Perm σ, dunklTaylorSum κ hκ (a ∘ e) z

lemma card_perm_ne_zero_complex : (Fintype.card (Equiv.Perm σ) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

/-- The actual average is complex Frechet differentiable on the whole Pi space. -/
theorem differentiable_symmetricDunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    Differentiable ℂ (symmetricDunklTaylorSum κ hκ a) := by
  unfold symmetricDunklTaylorSum
  apply Differentiable.const_mul
  exact Differentiable.fun_sum fun e _ => differentiable_dunklTaylorSum κ hκ (a ∘ e)

@[simp] theorem symmetricDunklTaylorSum_zero_variables (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : symmetricDunklTaylorSum κ hκ a (0 : σ → ℂ) = 1 := by
  simp [symmetricDunklTaylorSum]

@[simp] theorem symmetricDunklTaylorSum_zero_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (z : σ → ℂ) : symmetricDunklTaylorSum κ hκ (0 : σ → ℝ) z = 1 := by
  have he (e : Equiv.Perm σ) : ((0 : σ → ℝ) ∘ e) = 0 := rfl
  simp only [symmetricDunklTaylorSum, he, dunklTaylorSum_zero_spectrum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ card_perm_ne_zero_complex

/-- The same average may be taken in the complex evaluation variables. -/
theorem symmetricDunklTaylorSum_eq_average_variables (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    symmetricDunklTaylorSum κ hκ a z = (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ *
      ∑ e : Equiv.Perm σ, dunklTaylorSum κ hκ a (z ∘ e) := by
  unfold symmetricDunklTaylorSum
  congr 1
  have he (e : Equiv.Perm σ) : dunklTaylorSum κ hκ (a ∘ e) z =
      dunklTaylorSum κ hκ a (z ∘ e.symm) := by
    simpa only [Equiv.symm_symm] using dunklTaylorSum_permutation κ hκ e.symm a z
  simp_rw [he]
  let E : Equiv.Perm (Equiv.Perm σ) :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  exact Equiv.sum_comp E (fun e => dunklTaylorSum κ hκ a (z ∘ e))

/-- Spectrum permutation invariance of the constructed symmetric candidate. -/
theorem symmetricDunklTaylorSum_permutation_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (r : Equiv.Perm σ) (a : σ → ℝ) (z : σ → ℂ) :
    symmetricDunklTaylorSum κ hκ (a ∘ r) z = symmetricDunklTaylorSum κ hκ a z := by
  unfold symmetricDunklTaylorSum
  congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun e => dunklTaylorSum κ hκ (a ∘ e) z)

/-- Complex variable permutation invariance of the constructed symmetric candidate. -/
theorem symmetricDunklTaylorSum_permutation_variables (κ : ℝ) (hκ : 0 ≤ κ)
    (r : Equiv.Perm σ) (a : σ → ℝ) (z : σ → ℂ) :
    symmetricDunklTaylorSum κ hκ a (z ∘ r) = symmetricDunklTaylorSum κ hκ a z := by
  rw [symmetricDunklTaylorSum_eq_average_variables, symmetricDunklTaylorSum_eq_average_variables]
  congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun e => dunklTaylorSum κ hκ a (z ∘ e))

/-- Real-argument self-duality of the actual symmetric candidate. -/
theorem symmetricDunklTaylorSum_real_eval_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) :
    symmetricDunklTaylorSum κ hκ a (fun i => (b i : ℂ)) =
      symmetricDunklTaylorSum κ hκ b (fun i => (a i : ℂ)) := by
  rw [symmetricDunklTaylorSum_eq_average_variables κ hκ b]
  unfold symmetricDunklTaylorSum
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  exact dunklTaylorSum_real_eval_swap κ hκ (a ∘ e) b

end OrbitalBeta.Foundations
