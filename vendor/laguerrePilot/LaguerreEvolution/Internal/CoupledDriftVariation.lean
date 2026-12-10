module

public import LaguerreEvolution.Internal.CoupledCoefficientEnergy
import Mathlib.Tactic

/-! Actual absolute drift variation controls every time prefix. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_lipschitz_coupled_drift_variation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L C : ℝ≥0) (hf : LipschitzWith L f) (hfb : ∀ z, ‖f z‖ ≤ (C : ℝ))
    (Y Z : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P) (hZ2 : ∀ i t, MemLp (fun ω => Z t ω i) 2 P)
    (R : ℝ) (T : ℝ≥0) (hR : ∀ i s, s ≤ T → (∫ ω, (Y s ω i - Z s ω i) ^ 2 ∂P) ≤ R) :
    let V := adaptedTimePrimitive (fun t ω => ‖f (Y t ω) - f (Z t ω)‖) T
    MemLp V 2 P ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (L : ℝ) ^ 2 * (n : ℝ) * R * (T : ℝ) ^ 2 ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖∫ r in Ioc (0 : ℝ) (t : ℝ), f (Y r.toNNReal ω) - f (Z r.toNNReal ω)‖ ≤ V ω := by
  dsimp only
  let D := fun t ω => f (Y t ω) - f (Z t ω)
  let N := fun t ω => ‖D t ω‖
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hYa t)).sub (hf.continuous.comp_stronglyMeasurable (hZa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hYc, hZc] with ω hy hz
    exact (hf.continuous.comp hy).sub (hf.continuous.comp hz)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hDc.mono fun _ h => h.norm
  have hNb : ∀ᵐ ω ∂P, ∀ t, ‖N t ω‖ ≤ ((2 * C : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => by
      simp only [N, norm_norm]
      exact (norm_sub_le _ _).trans (by
        change ‖f (Y t ω)‖ + ‖f (Z t ω)‖ ≤ 2 * (C : ℝ)
        linarith [hfb (Y t ω), hfb (Z t ω)])
  have hV2 := adaptedTimePrimitive_memLp_two P ℱ N (fun t => (hDa t).norm) hNc (2 * C) hNb T
  obtain ⟨hi, he, hb⟩ := bounded_lipschitz_coupled_coefficient_time_energy ℱ n f L C hf hfb Y Z hYa hZa hYc hZc hY2 hZ2 R T hR
  have hpoint : ∀ᵐ ω ∂P, (adaptedTimePrimitive N T ω) ^ 2 ≤
      (T : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω ^ 2 := by
    filter_upwards [hNc, hNb] with ω hc hbω
    rw [adaptedTimePrimitive_eq_integral N ω hc T]
    have htime : MemLp (fun r : ℝ => N r.toNNReal ω) 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      apply (memLp_const (((2 * C : ℝ≥0) : ℝ))).of_le
        (hc.comp continuous_real_toNNReal).aestronglyMeasurable
      exact Eventually.of_forall fun r => by
        simpa only [Function.comp_def, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 * C : ℝ≥0) : ℝ))] using hbω r.toNNReal
    have hs := sq_integral_le_realMeasure_mul_integral_sq (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) _ htime
    have hvol : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).real univ = T := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal T.coe_nonneg]
    simpa only [hvol, N, Real.norm_eq_abs, sq_abs] using hs
  refine ⟨hV2, ?_, ?_⟩
  · calc
      _ ≤ ∫ ω, (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω ^ 2) ∂P :=
        integral_mono_ae hV2.integrable_sq (hi.const_mul _) hpoint
      _ = (T : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, D r.toNNReal ω ^ 2 ∂P) := by rw [integral_const_mul, he]
      _ ≤ (T : ℝ) * ((L : ℝ) ^ 2 * (n : ℝ) * R * T) := mul_le_mul_of_nonneg_left hb T.coe_nonneg
      _ = _ := by ring
  · filter_upwards [hDc] with ω hc t ht
    rw [adaptedTimePrimitive_eq_integral N ω hc.norm T]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_set
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hc.norm.comp continuous_real_toNNReal).intervalIntegrable 0 T)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩

end LaguerreGeneral.Internal
