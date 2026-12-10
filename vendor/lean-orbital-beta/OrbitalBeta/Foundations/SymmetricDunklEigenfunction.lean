module

public import OrbitalBeta.Foundations.DunklKernelSpan
public import OrbitalBeta.Foundations.SymmetricDunklTaylorSum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The constructed symmetric candidate satisfies EVERY symmetric complex
polynomial eigen-equation in the actual integral Dunkl operators, including
collisions. The operators act on an actual invariant function subspace and
are proved to commute there. This proves existence, not uniqueness among
all holomorphic functions and not the orbital integral representation. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def symmetricDunklSpanVector (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    dunklKernelSpan κ hκ (fun e : Equiv.Perm σ => a ∘ e) :=
  (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ •
    ∑ e : Equiv.Perm σ, dunklKernelSpanGenerator κ hκ (fun r : Equiv.Perm σ => a ∘ r) e

theorem symmetricDunklSpanVector_apply (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    (symmetricDunklSpanVector κ hκ a : (σ → ℂ) → ℂ) z =
      symmetricDunklTaylorSum κ hκ a z := by
  simp [symmetricDunklSpanVector, symmetricDunklTaylorSum, smul_eq_mul]

/-- The action is actual polynomial evaluation in the proved commuting
restrictions of the integral Dunkl operators, not a stipulated spectral map. -/
theorem dunklKernelSpanAction_symmetricDunklSpanVector (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℂ) (hp : p.IsSymmetric) :
    dunklKernelSpanAction κ hκ (fun e : Equiv.Perm σ => a ∘ e) p
      (symmetricDunklSpanVector κ hκ a) =
      aeval (fun i => (a i : ℂ)) p • symmetricDunklSpanVector κ hκ a := by
  have he (e : Equiv.Perm σ) :
      aeval (fun i => (a (e i) : ℂ)) p = aeval (fun i => (a i : ℂ)) p := by
    have h := aeval_rename e (fun i => (a i : ℂ)) p
    rw [hp e] at h
    exact h.symm
  have hgen (e : Equiv.Perm σ) :
      dunklKernelSpanAction κ hκ (fun r : Equiv.Perm σ => a ∘ r) p
          (dunklKernelSpanGenerator κ hκ (fun r : Equiv.Perm σ => a ∘ r) e) =
        aeval (fun i => (a i : ℂ)) p •
          dunklKernelSpanGenerator κ hκ (fun r : Equiv.Perm σ => a ∘ r) e := by
    rw [dunklKernelSpanAction_generator]
    change aeval (fun i => (a (e i) : ℂ)) p • _ = _
    rw [he]
  unfold symmetricDunklSpanVector
  rw [map_smul, map_sum]
  simp_rw [hgen]
  rw [← Finset.smul_sum]
  simp only [smul_smul]
  congr 1
  exact mul_comm _ _

/-- Source Theorem6.2's normalized symmetric eigenfunction EXISTENCE
component, with the operator domain displayed. Analytic uniqueness and
identification with the paper's orbital transform are separate obligations. -/
theorem exists_symmetric_dunkl_eigenfunction_in_span (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) :
    ∃ B : dunklKernelSpan κ hκ (fun e : Equiv.Perm σ => a ∘ e),
      Differentiable ℂ (B : (σ → ℂ) → ℂ) ∧
      (∀ (e : Equiv.Perm σ) (z : σ → ℂ), B.val (z ∘ e) = B.val z) ∧
      B.val 0 = 1 ∧
      ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
        dunklKernelSpanAction κ hκ (fun e : Equiv.Perm σ => a ∘ e) p B =
          aeval (fun i => (a i : ℂ)) p • B := by
  refine ⟨symmetricDunklSpanVector κ hκ a,
    differentiable_dunklKernelSpan _ _ _ _, ?_, ?_, ?_⟩
  · intro e z
    simp only [symmetricDunklSpanVector_apply]
    exact symmetricDunklTaylorSum_permutation_variables κ hκ e a z
  · simpa only [symmetricDunklSpanVector_apply] using
      symmetricDunklTaylorSum_zero_variables κ hκ a
  · exact dunklKernelSpanAction_symmetricDunklSpanVector κ hκ a

end OrbitalBeta.Foundations
