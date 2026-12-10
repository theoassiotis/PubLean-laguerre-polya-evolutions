module

public import LaguerreEvolution.Internal.BoundedItoMeshApproximation
public import LaguerreEvolution.Internal.FiniteQuadraticComparison
import Mathlib.Tactic

/-! Actual cutoff-integral energy bounds and the mean-absolute-to-in-measure producer. -/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma itoTimeWindow_realMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℝ≥0) :
    (volume.prod P).real (itoTimeWindow (Ω := Ω) T) = (T : ℝ) := by
  rw [measureReal_def, itoTimeWindow, ← prod_univ, Measure.prod_prod, measure_univ, mul_one,
    Real.volume_Ioc]
  simp only [sub_zero, ENNReal.toReal_ofReal T.coe_nonneg]

lemma bounded_cutoff_terminal_energy_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (C T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    (∫ ω, itoTerminalIsometry hB ℱ hBa hind H ω ^ 2 ∂P) ≤ (C : ℝ) ^ 2 * (T : ℝ) := by
  have hi : Integrable ((itoTimeWindow (Ω := Ω) T).indicator (fun _ => (C : ℝ) ^ 2)) (volume.prod P) :=
    (integrable_indicator_iff (itoTimeWindow_measurable T)).mpr
      (integrableOn_const (itoTimeWindow_measure_ne_top T))
  have hdom : ∀ᵐ z ∂volume.prod P,
      H.val z ^ 2 ≤ (itoTimeWindow T).indicator (fun _ => (C : ℝ) ^ 2) z := by
    filter_upwards [hH, (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hb]
      with z hHz hbz
    by_cases hz : z ∈ itoTimeWindow T
    · rw [hHz, horizonIntegrand, indicator_of_mem hz, indicator_of_mem hz]
      have hs := (sq_le_sq₀ (abs_nonneg (K z.1.toNNReal z.2)) C.coe_nonneg).mpr (hbz z.1.toNNReal)
      simpa only [sq_abs] using hs
    · rw [hHz, horizonIntegrand, indicator_of_notMem hz, indicator_of_notMem hz,
        zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∫ z, H.val z ^ 2 ∂volume.prod P := itoTerminalIsometry_energy hB ℱ hBa hind H
    _ ≤ ∫ z, (itoTimeWindow T).indicator (fun _ => (C : ℝ) ^ 2) z ∂volume.prod P :=
      integral_mono_ae (Lp.memLp H.val).integrable_sq hi hdom
    _ = _ := by
      rw [integral_indicator_const _ (itoTimeWindow_measurable T), itoTimeWindow_realMeasure,
        smul_eq_mul, mul_comm]

lemma real_tendstoInMeasure_of_mean_abs_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (fun ω => f n ω - g ω) P)
    (hlim : Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (nhds 0)) :
    TendstoInMeasure P f atTop g := by
  have he (n) : eLpNorm (f n - g) 1 P = ENNReal.ofReal (∫ ω, |f n ω - g ω| ∂P) := by
    have h := ofReal_integral_norm_eq_lintegral_enorm (hf n)
    rw [← eLpNorm_one_eq_lintegral_enorm (hf n).aestronglyMeasurable] at h
    simpa only [Real.norm_eq_abs, Pi.sub_def] using h.symm
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num)
  simpa only [he, Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hlim

end LaguerreGeneral.Internal
