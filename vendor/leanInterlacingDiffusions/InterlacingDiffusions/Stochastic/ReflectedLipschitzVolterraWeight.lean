module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzVolterraComparison
import Mathlib.Tactic

/-! Exponential time weights turn the actual Volterra estimate into a
geometric iteration on any finite horizon. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma exp_profile_time_integral_bound (R c : ℝ) (hR : 0 ≤ R) (hc : 0 < c)
    (t : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (t : ℝ), R * Real.exp (c * r)) ≤
      R * (c⁻¹ * Real.exp (c * t)) := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_comp_mul_left Real.exp hc.ne', integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (inv_nonneg.mpr hc.le)) hR

lemma weighted_volterra_integral_bound (k R c : ℝ) (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hc : 0 < c) (hkc : 4 * k ≤ c) (t : ℝ≥0) :
    k * (∫ r in Ioc (0 : ℝ) (t : ℝ), R * Real.exp (c * r)) ≤
      R * (1 / 4 : ℝ) * Real.exp (c * t) := by
  have hratio : k / c ≤ 1 / 4 := (div_le_iff₀ hc).mpr (by linarith)
  calc
    _ ≤ k * (R * (c⁻¹ * Real.exp (c * t))) :=
      mul_le_mul_of_nonneg_left (exp_profile_time_integral_bound R c hR hc t) hk
    _ = (k / c) * (R * Real.exp (c * t)) := by ring
    _ ≤ (1 / 4 : ℝ) * (R * Real.exp (c * t)) :=
      mul_le_mul_of_nonneg_right hratio (mul_nonneg hR (Real.exp_nonneg _))
    _ = _ := by ring

theorem reflected_picard_successor_weighted_uniform_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (Y Z : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ t, MemLp (Y t) 2 P) (hZ2 : ∀ t, MemLp (Z t) 2 P)
    (T : ℝ≥0) (R c : ℝ) (hRnonneg : 0 ≤ R) (hc : 0 < c)
    (hweight : 4 * (8 * (Lb : ℝ) ^ 2 * T + 32 * (Lσ : ℝ) ^ 2) ≤ c)
    (hR : ∀ s ≤ T, (∫ ω, (Y s ω - Z s ω) ^ 2 ∂P) ≤ R * Real.exp (c * s))
    (ξ : Ω → ℝ) (D E : Ω → Reflection.GlobalData) (I J : ℝ≥0 → Ω → ℝ)
    (hwall : ∀ ω, (D ω).lower = (E ω).lower ∧ (D ω).upper = (E ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ t, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω)
    (hE : ∀ᵐ ω ∂P, ∀ t, (E ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Z r.toNNReal ω)) + J t ω)
    (hI : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Y s ω)) t ∧
        I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hJ : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Z s ω)) t ∧
        J t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hDa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hEa : StronglyAdapted ℱ (additiveReflectedPath E))
    (hIm : Martingale I ℱ P) (hJm : Martingale J ℱ P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hI2 : ∀ t, MemLp (I t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P) :
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t, t ≤ T →
        ‖additiveReflectedPath D t ω - additiveReflectedPath E t ω‖ ≤ U ω) ∧
      (∫ ω, U ω ^ 2 ∂P) ≤
        R * (1 / 4 : ℝ) * Real.exp (c * T)
 := by
  obtain ⟨U, hU2, hUbound, hUe⟩ := reflected_picard_successor_uniform_profile_bound
    hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ Y Z hYa hZa hYc hZc hY2 hZ2
    T (fun r => R * Real.exp (c * r))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) hR
    ξ D E I J hwall hD hE hI hJ hDa hEa hIm hJm hIc hJc hI2 hJ2
  refine ⟨U, hU2, hUbound, hUe.trans ?_⟩
  exact weighted_volterra_integral_bound _ R c (by positivity) hRnonneg hc hweight T

end InterlacingDiffusions.Stochastic
