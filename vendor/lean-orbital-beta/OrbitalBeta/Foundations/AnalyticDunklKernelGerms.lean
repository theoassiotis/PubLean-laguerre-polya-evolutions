module

public import OrbitalBeta.Foundations.AnalyticDunklGermAlgebra
public import OrbitalBeta.Foundations.DunklKernelPowerSeries
public import OrbitalBeta.Foundations.DunklTaylorGlobalEigenfunction
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The explicitly constructed joint kernel and symmetric average as actual
analytic germs, with eigen-equations for the genuine polynomial germ action.
No arbitrary competitor-span restriction or orbital identification is used. -/
@[expose] public section
noncomputable section
open Filter MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual germ of the constructed entire joint kernel. -/
def dunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    analyticGermSubmodule (σ := σ) :=
  analyticGermOfFunction (analyticOnNhd_dunklTaylorSum κ hκ a 0 (by simp))

@[simp] theorem coe_dunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    (dunklKernelAnalyticGerm κ hκ a : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      (dunklTaylorSum κ hκ a : Germ (𝓝 (0 : σ → ℂ)) ℂ) := rfl

@[simp] theorem analyticGermValue_dunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : analyticGermValue (dunklKernelAnalyticGerm κ hκ a) = 1 := by
  simp [dunklKernelAnalyticGerm]

/-- Each actual descended operator acts on the actual kernel germ spectrally. -/
theorem analyticDunklGerm_dunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (i : σ) :
    analyticDunklGerm κ i (dunklKernelAnalyticGerm κ hκ a) =
      (a i : ℂ) • dunklKernelAnalyticGerm κ hκ a := by
  apply Subtype.ext
  change (dunklAnalytic κ i (dunklTaylorSum κ hκ a) : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
    ((fun z => (a i : ℂ)*dunklTaylorSum κ hκ a z) : Germ (𝓝 (0 : σ → ℂ)) ℂ)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => dunklAnalytic_dunklTaylorSum κ hκ a i z)

/-- Every complex polynomial acts by evaluation at the real spectrum cast to complex. -/
theorem analyticDunklGermAction_dunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℂ) :
    analyticDunklGermAction κ p (dunklKernelAnalyticGerm κ hκ a) =
      eval (fun i => (a i : ℂ)) p • dunklKernelAnalyticGerm κ hκ a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p i hp =>
    rw [analyticDunklGermAction_mul_apply, analyticDunklGermAction_X_apply,
      analyticDunklGerm_dunklKernelAnalyticGerm, map_smul, hp]
    simp only [map_mul, eval_X, smul_smul]
    congr 1
    exact mul_comm _ _

/-- The actual germ of the constructed entire symmetric permutation average. -/
def symmetricDunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    analyticGermSubmodule (σ := σ) :=
  analyticGermOfFunction (analyticOnNhd_symmetricDunklTaylorSum κ hκ a 0 (by simp))

@[simp] theorem coe_symmetricDunklKernelAnalyticGerm (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) :
    (symmetricDunklKernelAnalyticGerm κ hκ a : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      (symmetricDunklTaylorSum κ hκ a : Germ (𝓝 (0 : σ → ℂ)) ℂ) := rfl

@[simp] theorem analyticGermValue_symmetricDunklKernelAnalyticGerm
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    analyticGermValue (symmetricDunklKernelAnalyticGerm κ hκ a) = 1 := by
  simp [symmetricDunklKernelAnalyticGerm]

/-- The actual symmetric function germ is its normalized finite average of actual kernel germs. -/
theorem symmetricDunklKernelAnalyticGerm_eq_average (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) :
    symmetricDunklKernelAnalyticGerm κ hκ a =
      (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ •
        ∑ e : Equiv.Perm σ, dunklKernelAnalyticGerm κ hκ (a ∘ e) := by
  apply Subtype.ext
  simp only [Submodule.coe_smul, Submodule.coe_sum,
    coe_symmetricDunklKernelAnalyticGerm, coe_dunklKernelAnalyticGerm]
  have hsum : (((∑ e : Equiv.Perm σ, dunklTaylorSum κ hκ (a ∘ e)) :
      (σ → ℂ) → ℂ) : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      ∑ e : Equiv.Perm σ, (dunklTaylorSum κ hκ (a ∘ e) : Germ (𝓝 (0 : σ → ℂ)) ℂ) :=
    map_sum (Germ.coeAddHom (𝓝 (0 : σ → ℂ))) _ _
  rw [← hsum, ← Germ.coe_smul]
  congr 1
  funext z
  simp [symmetricDunklTaylorSum, smul_eq_mul]

/-- ALL native symmetric complex polynomial equations hold in the actual
analytic-germ action, not merely in a chosen finite function span. -/
theorem analyticDunklGermAction_symmetricDunklKernelAnalyticGerm
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (p : MvPolynomial σ ℂ) (hp : p.IsSymmetric) :
    analyticDunklGermAction κ p (symmetricDunklKernelAnalyticGerm κ hκ a) =
      eval (fun i => (a i : ℂ)) p • symmetricDunklKernelAnalyticGerm κ hκ a := by
  have he (e : Equiv.Perm σ) :
      eval (fun i => (a (e i) : ℂ)) p = eval (fun i => (a i : ℂ)) p := by
    have h := eval_rename e (fun i => (a i : ℂ)) p
    rw [hp e] at h
    exact h.symm
  rw [symmetricDunklKernelAnalyticGerm_eq_average, map_smul, map_sum]
  simp_rw [analyticDunklGermAction_dunklKernelAnalyticGerm]
  change (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ •
      ∑ e : Equiv.Perm σ, eval (fun i => (a (e i) : ℂ)) p •
        dunklKernelAnalyticGerm κ hκ (a ∘ e) = _
  simp_rw [he]
  rw [← Finset.smul_sum]
  simp only [smul_smul]
  congr 1
  exact mul_comm _ _

end OrbitalBeta.Foundations
