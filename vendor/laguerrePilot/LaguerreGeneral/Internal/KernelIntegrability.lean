module

public import LaguerreGeneral.Internal.DensityFactor
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- General finite-dimensional density integrability, obtained by isolating the endpoint powers.
No Dixon–Anderson mass-one or polynomial-action identity is assumed. -/
lemma density_integrable (n : ℕ) (β θ : ℝ) (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (x : Fin (n + 1) → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x) :
    Integrable (dixonAndersonDensityExpr n θ x)
      ((volume : Measure (Fin n → ℝ)).restrict (interlacingRegion n x)) := by
  have hw := endpointProduct_integrable n β θ hβ hθ x hx0 hxs
  obtain ⟨C, hC⟩ := (isCompact_interlacingRegion n x).exists_bound_of_continuousOn
    (continuousOn_smoothDensityFactor n θ x hxs)
  apply (hw.const_mul C).mono'
    (measurable_dixonAndersonDensityExpr n θ x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_interlacingRegion n x)] with y hy
  rw [density_factorization, norm_mul]
  have hW : 0 ≤ ∏ i : Fin n, endpointWeight θ (x i.castSucc) (x i.succ) (y i) := by
    apply Finset.prod_nonneg
    intro i _
    exact endpointWeight_nonneg _ _ _ _
  rw [Real.norm_of_nonneg hW]
  exact mul_le_mul_of_nonneg_right (hC y hy) hW

/-- The actual Dixon–Anderson expression has finite mass in every dimension.
This is weaker than normalization and suffices for compactly supported polynomial tests. -/
lemma dixonAnderson_finite (n : ℕ) (β θ : ℝ) (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (x : Fin (n + 1) → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x) :
    IsFiniteMeasure (dixonAndersonMeasureExpr n θ x) := by
  have ht : 0 < θ := by linarith only [hβ, hθ]
  have hpdf : Measurable (fun y => ENNReal.ofReal (dixonAndersonDensityExpr n θ x y)) :=
    (measurable_dixonAndersonDensityExpr n θ x).ennreal_ofReal
  have htop : ∀ᵐ y ∂((volume : Measure (Fin n → ℝ)).restrict (interlacingRegion n x)),
      ENNReal.ofReal (dixonAndersonDensityExpr n θ x y) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi := density_integrable n β θ hβ hθ x hx0 hxs
  have h1 : Integrable (fun _ : Fin n → ℝ => (1 : ℝ))
      (dixonAndersonMeasureExpr n θ x) := by
    apply (integrable_withDensity_iff hpdf htop).mpr
    apply hi.congr
    filter_upwards [ae_restrict_mem (measurableSet_interlacingRegion n x)] with y hy
    rw [one_mul, ENNReal.toReal_ofReal
      (dixonAndersonDensityExpr_nonneg n θ ht x hxs.monotone hy)]
  exact (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp h1

end LaguerreGeneral.Internal
