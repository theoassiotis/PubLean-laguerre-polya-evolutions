module

public import HuaPickrell.RawIntertwining
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Scalar analytic endpoint identities needed by the two block integrations in §8. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace HuaPickrell
namespace RawIntertwining

noncomputable def scalarCDF (p : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ u in Iic b, p a u

private theorem continuous_fixed_second {f : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry f)) (u : ℝ) : Continuous (fun a => f a u) :=
  h.comp (continuous_id.prodMk continuous_const)

private theorem continuous_fixed_first {f : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry f)) (a : ℝ) : Continuous (f a) :=
  h.comp (continuous_const.prodMk continuous_id)

set_option backward.isDefEq.respectTransparency false in
private theorem derivative_integral_from_envelope {p c : ℝ → ℝ → ℝ}
    (hp : ∀ a, Integrable (p a) volume)
    (hc : Continuous (Function.uncurry c))
    (hbound : ∀ a b : ℝ, ∃ G : ℝ → ℝ, Integrable G volume ∧
      ∀ v ∈ Icc a b, ∀ u, ‖c v u‖ ≤ G u)
    (hderiv : ∀ a u : ℝ, HasDerivAt (fun v => p v u) (-c a u) a)
    (a : ℝ) {μ : Measure ℝ} (hμ : μ ≤ volume) :
    Integrable (c a) μ ∧ HasDerivAt (fun v => ∫ u, p v u ∂μ) (-(∫ u, c a u ∂μ)) a := by
  obtain ⟨G, hGi, hGb⟩ := hbound (a - 1) (a + 1)
  have hS : Icc (a - 1) (a + 1) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hNegMeas := ((continuous_fixed_first hc a).neg).aestronglyMeasurable (μ := μ)
  have hG' := hGi.mono_measure hμ
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := p) (F' := fun v u => -c v u) hS
    (Eventually.of_forall fun v => ((hp v).mono_measure hμ).aestronglyMeasurable)
    ((hp a).mono_measure hμ) hNegMeas
    (Eventually.of_forall fun u v hv => by simpa only [norm_neg] using hGb v hv u)
    hG' (Eventually.of_forall fun u v _ => hderiv v u)
  exact ⟨integrable_neg_iff.mp h.1, by simpa only [integral_neg] using h.2⟩

private theorem integral_Ici_eq_total_sub_Iic {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℝ) :
    (∫ u in Ici b, f u) = (∫ u, f u) - ∫ u in Iic b, f u := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := intervalIntegral.integral_Iic_add_Ioi (b := b) hf.integrableOn hf.integrableOn
  linarith only [h]

private theorem integral_Icc_eq_Iic_sub_Iic {f : ℝ → ℝ} (hf : Integrable f volume) {b d : ℝ}
    (hbd : b ≤ d) : (∫ u in Icc b d, f u) = (∫ u in Iic d, f u) - ∫ u in Iic b, f u := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbd]
  exact (intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn).symm

private theorem integral_Icc_eq_neg_derivative {f g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ a, HasDerivAt f (-g a) a) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Icc a b, g u) = f a - f b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hg.neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab] at h
  rw [integral_Icc_eq_integral_Ioc]
  linarith only [h]

set_option backward.isDefEq.respectTransparency false in
/-- The §8 endpoint identities follow from the scalar probability density, a continuous
start derivative, and an integrable envelope uniform on compact intervals of starts. -/
theorem endpointInput_of_scalar_derivative {p c : ℝ → ℝ → ℝ}
    (hp : ∀ a, Integrable (p a) volume)
    (hmass : ∀ a, (∫ u, p a u) = 1)
    (hc : Continuous (Function.uncurry c))
    (hbound : ∀ a b : ℝ, ∃ G : ℝ → ℝ, Integrable G volume ∧
      ∀ v ∈ Icc a b, ∀ u, ‖c v u‖ ≤ G u)
    (hderiv : ∀ a u : ℝ, HasDerivAt (fun v => p v u) (-c a u) a)
    (hr : Continuous (Function.uncurry (negativeStartDerivative (scalarCDF p)))) :
    EndpointInput p (scalarCDF p) c (negativeStartDerivative (scalarCDF p)) := by
  have hAll a := derivative_integral_from_envelope hp hc hbound hderiv a
    (le_rfl : (volume : Measure ℝ) ≤ volume)
  have hci (a b : ℝ) := (derivative_integral_from_envelope hp hc hbound hderiv a
    (Measure.restrict_le_self (s := Iic b))).2
  have hCDF (a b : ℝ) : HasDerivAt (fun v => scalarCDF p v b)
      (-(∫ u in Iic b, c a u)) a := hci a b
  have hneg (a b : ℝ) : negativeStartDerivative (scalarCDF p) a b = ∫ u in Iic b, c a u := by
    simp only [negativeStartDerivative, (hCDF a b).deriv, neg_neg]
  have hzero (a : ℝ) : (∫ u, c a u) = 0 := by
    have hh := (hAll a).2.unique (show HasDerivAt (fun v => ∫ u, p v u) 0 a by
      simp only [hmass]
      exact hasDerivAt_const a (1 : ℝ))
    linarith only [hh]
  refine ⟨hp, fun a => (hAll a).1, ?_, ?_, hmass, fun _ _ => rfl, ?_, ?_, hzero,
    fun a b => (hneg a b).symm, ?_, ?_, ?_, ?_⟩
  · intro u a b
    exact (continuous_fixed_second hc u).continuousOn.integrableOn_compact isCompact_Icc
  · intro z a b
    exact (continuous_fixed_second hr z).continuousOn.integrableOn_compact isCompact_Icc
  · intro a b
    rw [integral_Ici_eq_total_sub_Iic (hp a), hmass a]
    rfl
  · intro a b d hbd
    exact integral_Icc_eq_Iic_sub_Iic (hp a) hbd
  · intro a b
    rw [integral_Ici_eq_total_sub_Iic (hAll a).1, hzero, hneg, zero_sub]
  · intro a b d hbd
    rw [hneg a d, hneg a b]
    exact integral_Icc_eq_Iic_sub_Iic (hAll a).1 hbd
  · intro u a b hab
    exact integral_Icc_eq_neg_derivative (continuous_fixed_second hc u) (fun a => hderiv a u) hab
  · intro z a b hab
    apply integral_Icc_eq_neg_derivative (continuous_fixed_second hr z) ?_ hab
    intro v
    rw [hneg v z]
    exact hCDF v z

end RawIntertwining
end HuaPickrell
