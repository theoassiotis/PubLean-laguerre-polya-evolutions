import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Martingale.Basic

/-! Fixed-time second-moment control for almost-everywhere limits of martingales.
The second-moment bound passes by Fatou, and the martingale identities pass by
Vitali's theorem and continuity of past-event integrals in L¹. -/

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace ISDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private theorem eLpNorm_two_sq_eq_ofReal_integral_sq {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hfs : Integrable (fun w => f w ^ 2) P) :
    eLpNorm f 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ w, f w ^ 2 ∂P) := by
  have hNorm := eLpNorm_norm_rpow (p := 1) f hf (show (0 : ℝ) < 2 by norm_num)
  calc
    eLpNorm f 2 P ^ (2 : ℝ) = eLpNorm (fun w => f w ^ 2) 1 P := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, one_mul, ENNReal.ofReal_ofNat]
        using hNorm.symm
    _ = ENNReal.ofReal (∫ w, f w ^ 2 ∂P) := by
      rw [eLpNorm_one_eq_lintegral_enorm hfs.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hfs (Eventually.of_forall fun w => sq_nonneg (f w))]
      exact lintegral_congr fun w => by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]

private theorem unifIntegrable_one_of_eLpNorm_two_le {f : ℕ → Ω → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hBound : ∀ n, eLpNorm (f n) 2 P ≤ C) :
    UnifIntegrable f 1 P := by
  rw [UnifIntegrable]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (show 0 < (1 / 2 : ℝ) by norm_num))
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun ε => ?_)
  simp only [iSup_le_iff]
  intro n A hA
  calc
    eLpNorm (f n) 1 (P.restrict A) ≤
        eLpNorm (f n) 2 (P.restrict A) * P A ^ (1 / 2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (hf n).restrict using 1
      rw [Measure.restrict_apply_univ]
      norm_num
    _ ≤ C * ε ^ (1 / 2 : ℝ) := by
      gcongr
      · exact (eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans (hBound n)

/-- Almost-everywhere convergence and a uniform second-moment bound imply
the same second-moment bound for the limit and convergence in L¹. -/
theorem l1_tendsto_of_ae_tendsto_of_uniform_secondMoment [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : AEStronglyMeasurable g P)
    (hConv : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w))) (D : ℝ)
    (hSecond : ∀ n, Integrable (fun w => f n w ^ 2) P ∧
      (∫ w, f n w ^ 2 ∂P) ≤ D) :
    (Integrable (fun w => g w ^ 2) P ∧ (∫ w, g w ^ 2 ∂P) ≤ D) ∧
      Tendsto (fun n => eLpNorm (f n - g) 1 P) atTop (𝓝 0) := by
  have hD : 0 ≤ D := (integral_nonneg fun w => sq_nonneg (f 0 w)).trans (hSecond 0).2
  let C := ENNReal.ofReal D ^ (1 / 2 : ℝ)
  have hC : C ≠ ∞ := by dsimp [C]; finiteness
  have hPow : ∀ z : ℝ≥0∞, z ≤ C ↔ z ^ (2 : ℝ) ≤ ENNReal.ofReal D := by
    intro z
    simpa only [C, one_div] using
      (ENNReal.le_rpow_inv_iff (x := z) (y := ENNReal.ofReal D) (show (0 : ℝ) < 2 by norm_num))
  have hBound (n : ℕ) : eLpNorm (f n) 2 P ≤ C := by
    rw [hPow, eLpNorm_two_sq_eq_ofReal_integral_sq (hf n) (hSecond n).1]
    exact ENNReal.ofReal_le_ofReal (hSecond n).2
  have hLimBound : eLpNorm g 2 P ≤ C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hBound) hf hg hConv
  have hgLp : MemLp g 2 P := hLimBound.trans_lt hC.lt_top
  have hgs := hgLp.integrable_sq
  refine ⟨⟨hgs, ?_⟩, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf
    (hgLp.mono_exponent (by norm_num)) (unifIntegrable_one_of_eLpNorm_two_le hC hf hBound) hConv⟩
  have h := (hPow _).mp hLimBound
  rw [eLpNorm_two_sq_eq_ofReal_integral_sq hg hgs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hD).mp h

/-- A strongly adapted almost-everywhere pointwise limit of real martingales,
with a uniform second-moment bound at each fixed time, is a martingale with
the same bounds. The almost-everywhere events may depend on the time. -/
theorem martingale_of_ae_tendsto_of_uniform_secondMoment
    {ι : Type*} [Preorder ι] [IsFiniteMeasure P]
    (ℱ : Filtration ι mΩ) (Mn : ℕ → ι → Ω → ℝ) (M : ι → Ω → ℝ)
    (hMn : ∀ n, Martingale (Mn n) ℱ P) (hMa : StronglyAdapted ℱ M)
    (hConv : ∀ t, ∀ᵐ w ∂P, Tendsto (fun n => Mn n t w) atTop (𝓝 (M t w)))
    (D : ι → ℝ)
    (hSecond : ∀ n t, Integrable (fun w => Mn n t w ^ 2) P ∧
      (∫ w, Mn n t w ^ 2 ∂P) ≤ D t) :
    Martingale M ℱ P ∧ ∀ t, Integrable (fun w => M t w ^ 2) P ∧
      (∫ w, M t w ^ 2 ∂P) ≤ D t := by
  have hm t : AEStronglyMeasurable (M t) P := ((hMa t).mono (ℱ.le t)).aestronglyMeasurable
  have hLim t := l1_tendsto_of_ae_tendsto_of_uniform_secondMoment
    (fun n => Mn n t) (M t) (fun n => ((hMn n).integrable t).aestronglyMeasurable)
    (hm t) (hConv t) (D t) (fun n => hSecond n t)
  have hi t : Integrable (M t) P :=
    ((memLp_two_iff_integrable_sq (hm t)).mpr (hLim t).1.1).integrable (by norm_num)
  refine ⟨⟨hMa, fun s t hst => ?_⟩, fun t => (hLim t).1⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (hMa s).aestronglyMeasurable
  have hI u := tendsto_setIntegral_of_L1' (M u)
    (Eventually.of_forall fun n => (hMn n).integrable u) (hLim u).2 A
  exact tendsto_nhds_unique (hI s) ((hI t).congr fun n => ((hMn n).setIntegral_eq hst hA).symm)

end ISDE
