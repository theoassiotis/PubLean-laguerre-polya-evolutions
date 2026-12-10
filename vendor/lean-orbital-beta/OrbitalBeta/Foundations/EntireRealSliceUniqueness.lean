module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Entire complex functions on a finite coordinate space are determined by
their values on the actual coordinatewise real slice. The scalar identity
principle is applied one coordinate at a time; no separate analyticity or
analyticity inferred from C1 is assumed. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace OrbitalBeta.Foundations

/-- Scalar entire functions agreeing on the real axis agree everywhere.
The actual embedded punctured real neighborhood supplies accumulation at zero. -/
theorem entire_eq_of_eq_on_real_axis (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hreal : ∀ r : ℝ, f (r : ℂ) = g (r : ℂ)) : f = g := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro r hr
    simpa using hr
  apply hf.eq_of_frequently_eq hg (z₀ := 0)
  apply ht.frequently
  exact (Eventually.of_forall hreal).frequently

/-- Scalar complex differentiability suffices, using the genuine
one-dimensional holomorphic-to-analytic theorem. -/
theorem differentiable_eq_of_eq_on_real_axis (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hreal : ∀ r : ℝ, f (r : ℂ) = g (r : ℂ)) : f = g :=
  entire_eq_of_eq_on_real_axis f g (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) hreal

/-- Updating one coordinate is genuinely complex differentiable. -/
theorem differentiable_coordinateUpdate {σ : Type*} [Fintype σ] [DecidableEq σ]
    (z : σ → ℂ) (i : σ) : Differentiable ℂ (Function.update z i) :=
  fun w => (hasFDerivAt_update (𝕜 := ℂ) (i := i) z w).differentiableAt

/-- A genuine entire function on finite-dimensional complex coordinate space
is determined by its values on ALL coordinatewise real vectors. Empty
coordinate types are included and require no nonempty instance. -/
theorem differentiable_eq_of_eq_on_real_slice {σ : Type*} [Fintype σ]
    (f g : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hreal : ∀ a : σ → ℝ, f (fun i => (a i : ℂ)) = g (fun i => (a i : ℂ))) :
    f = g := by
  classical
  have hfinite : ∀ s : Finset σ, ∀ z : σ → ℂ,
      (∀ i, i ∉ s → (z i).im = 0) → f z = g z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have hcast : (fun i => ((z i).re : ℂ)) = z := by
        funext i
        apply Complex.ext
        · simp
        · simpa using (hz i (Finset.notMem_empty i)).symm
      rw [← hcast]
      exact hreal (fun i => (z i).re)
    | @insert i s his ih =>
      intro z hz
      have hF : Differentiable ℂ (fun w : ℂ => f (Function.update z i w)) :=
        hf.comp (differentiable_coordinateUpdate z i)
      have hG : Differentiable ℂ (fun w : ℂ => g (Function.update z i w)) :=
        hg.comp (differentiable_coordinateUpdate z i)
      have hline : (fun w : ℂ => f (Function.update z i w)) =
          fun w : ℂ => g (Function.update z i w) := by
        apply differentiable_eq_of_eq_on_real_axis _ _ hF hG
        intro r
        apply ih
        intro j hjs
        by_cases hji : j = i
        · subst j
          simp
        · rw [Function.update_of_ne hji]
          exact hz j (by simp [hji, hjs])
      simpa only [Function.update_eq_self] using congrFun hline (z i)
  funext z
  exact hfinite Finset.univ z (by simp)

/-- Analytic entire functions are in particular covered by real-slice
uniqueness. No converse from multivariate differentiability is used. -/
theorem entire_eq_of_eq_on_real_slice {σ : Type*} [Fintype σ]
    (f g : (σ → ℂ) → ℂ)
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hreal : ∀ a : σ → ℝ, f (fun i => (a i : ℂ)) = g (fun i => (a i : ℂ))) :
    f = g :=
  differentiable_eq_of_eq_on_real_slice f g
    (fun z => (hf z (mem_univ z)).differentiableAt)
    (fun z => (hg z (mem_univ z)).differentiableAt) hreal

end OrbitalBeta.Foundations
