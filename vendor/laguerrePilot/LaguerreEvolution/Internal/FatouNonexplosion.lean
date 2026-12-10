module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! A uniform nonnegative L¹ bound excludes pointwise explosion almost everywhere. -/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace LaguerreGeneral.Internal

lemma ae_not_tendsto_atTop_of_uniform_integral_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ)
    (hFi : ∀ k,Integrable (F k) μ) (hFn : ∀ k,∀ᵐ z ∂μ,0 ≤ F k z)
    (C : ℝ) (hbound : ∀ k,(∫ z,F k z ∂μ) ≤ C) :
    ∀ᵐ z ∂μ,¬Tendsto (fun k => F k z) atTop atTop := by
  let G := fun k z => ENNReal.ofReal (F k z)
  have hGm (k) : AEMeasurable (G k) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hFi k).aestronglyMeasurable.aemeasurable
  have hGi (k) : (∫⁻ z,G k z ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi k) (hFn k)]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hfatou : (∫⁻ z,liminf (fun k => G k z) atTop ∂μ) < ∞ :=
    lt_of_le_of_lt ((lintegral_liminf_le' hGm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hGi))) ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.liminf hGm) hfatou.ne] with z hz
  intro htop
  have ht : Tendsto (fun k => G k z) atTop (𝓝 ∞) := ENNReal.tendsto_ofReal_atTop.comp htop
  rw [ht.liminf_eq] at hz
  exact (lt_irrefl ∞) hz

end LaguerreGeneral.Internal
