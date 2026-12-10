module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating genuine uniformly dominated multilinear power series over
[0,1]. All integrability and convergence estimates concern the actual
coefficient family, independently of any special Dunkl kernel bounds. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem interval01_mem_Icc {t : ℝ} (ht : t ∈ uIoc (0:ℝ) 1) :
    t ∈ Icc (0:ℝ) 1 := by
  rw [uIoc_of_le zero_le_one] at ht
  exact ⟨ht.1.le, ht.2⟩

def integratedPowerSeries (q : ℝ → FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ E F := fun n => ∫ t in (0:ℝ)..1, q t n

theorem integratedPowerSeries_apply (q : ℝ → FormalMultilinearSeries ℂ E F)
    (hq : ∀ n, Continuous (fun t => q t n)) (n : ℕ) (m : Fin n → E) :
    integratedPowerSeries q n m = ∫ t in (0:ℝ)..1, q t n m := by
  exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F m).intervalIntegral_comp_comm ((hq n).intervalIntegrable 0 1)).symm

omit [CompleteSpace F] in
theorem norm_integratedPowerSeries_le (q : ℝ → FormalMultilinearSeries ℂ E F)
    (p : FormalMultilinearSeries ℂ E G)
    (hbound : ∀ n t, t ∈ Icc (0:ℝ) 1 → ‖q t n‖ ≤ ‖p n‖) (n : ℕ) :
    ‖integratedPowerSeries q n‖ ≤ ‖p n‖ := by
  simpa only [integratedPowerSeries, sub_zero, abs_one, mul_one, one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (C := ‖p n‖) (f := fun t => q t n)
      (fun t ht => hbound n t (interval01_mem_Icc ht)))

omit [CompleteSpace F] in
theorem radius_le_integratedPowerSeries (q : ℝ → FormalMultilinearSeries ℂ E F)
    (p : FormalMultilinearSeries ℂ E G)
    (hbound : ∀ n t, t ∈ Icc (0:ℝ) 1 → ‖q t n‖ ≤ ‖p n‖) :
    p.radius ≤ (integratedPowerSeries q).radius :=
  FormalMultilinearSeries.radius_le_of_le (norm_integratedPowerSeries_le q p hbound)

theorem hasFPowerSeriesOnBall_integral (q : ℝ → FormalMultilinearSeries ℂ E F)
    (p : FormalMultilinearSeries ℂ E G) (g : ℝ → E → F) (r : ℝ≥0∞)
    (hr : 0 < r) (hrp : r ≤ p.radius)
    (hq : ∀ n, Continuous (fun t => q t n))
    (hbound : ∀ n t, t ∈ Icc (0:ℝ) 1 → ‖q t n‖ ≤ ‖p n‖)
    (hg : ∀ t, t ∈ Icc (0:ℝ) 1 → HasFPowerSeriesOnBall (g t) (q t) 0 r) :
    HasFPowerSeriesOnBall (fun z => ∫ t in (0:ℝ)..1, g t z)
      (integratedPowerSeries q) 0 r := by
  refine ⟨hrp.trans (radius_le_integratedPowerSeries q p hbound), hr, ?_⟩
  intro z hz
  have hzr : (‖z‖₊ : ℝ≥0∞) < p.radius := by
    apply lt_of_lt_of_le _ hrp
    simpa only [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm] using hz
  have hs := p.summable_norm_mul_pow hzr
  have hd := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0:ℝ)) (b := 1) (μ := volume)
    (F := fun n t => q t n (fun _ => z)) (f := fun t => g t z)
    (fun n _ => ‖p n‖ * ‖z‖^n)
    (fun n => ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F
      (fun _ => z)).continuous.comp (hq n)).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun t ht =>
      ((q t n).le_opNorm (fun _ => z)).trans (by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          using mul_le_mul_of_nonneg_right (hbound n t (interval01_mem_Icc ht))
            (pow_nonneg (norm_nonneg z) n))))
    (ae_of_all _ (fun _ _ => hs)) intervalIntegrable_const
    (ae_of_all _ (fun t ht => by
      simpa only [zero_add] using (hg t (interval01_mem_Icc ht)).hasSum hz))
  simpa only [integratedPowerSeries_apply q hq, zero_add] using hd

end OrbitalBeta.Foundations
