import ISDE.Finite.ContinuousClosedExitMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-! Eventwise integration by parts for a bounded martingale and an ordinary
adapted time primitive. It uses only conditional expectation and Fubini. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ISDE.Finite

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem setIntegral_mul_martingale_eq (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℂ) (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (a : Ω → ℂ) (ha : AEStronglyMeasurable[ℱ s] a P)
    (hat : Integrable (fun w => a w * M t w) P) :
    (∫ w in A, a w * M t w ∂P) = ∫ w in A, a w * M s w ∂P := by
  rw [← setIntegral_condExp (ℱ.le s) hat hA]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  have h := condExp_bilin_of_aestronglyMeasurable_left
    (m := ℱ s) (ContinuousLinearMap.mul ℝ ℂ) ha hat (hM.integrable t)
  filter_upwards [h,hM.condExp_ae_eq hst] with w hw he
  exact hw.trans (congrArg _ he)

/-- The martingale part of a bounded product with an ordinary absolutely
continuous multiplier. The density can be a.e. adapted at each time,
which accommodates raw closed-exit stopping. -/
theorem setIntegral_adaptedIntegral_mul_martingale (ℱ : Filtration ℝ≥0 mΩ)
    (M V : ℝ≥0 → Ω → ℂ) (hM : Martingale M ℱ P) (hV : StronglyAdapted ℱ V)
    (a : ℝ≥0 → Ω → ℂ) (hla : ∀ r, AEStronglyMeasurable[ℱ r] (a r) P)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (K L B : ℝ) (hK : ∀ᵐ w ∂P, ∀ r, ‖a r w‖ ≤ K)
    (hL : ∀ᵐ w ∂P, ∀ r, ‖M r w‖ ≤ L)
    (hB : ∀ᵐ w ∂P, ∀ r, ‖V r w‖ ≤ B)
    (ham : AEStronglyMeasurable (fun p : ℝ × Ω => a p.1.toNNReal p.2) (volume.prod P))
    (hMm : AEStronglyMeasurable (fun p : ℝ × Ω => M p.1.toNNReal p.2) (volume.prod P))
    (he : ∀ᵐ w ∂P, V t w - V s w = ∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w) :
    (∫ w in A, V t w * M t w ∂P) - (∫ w in A, V s w * M s w ∂P) =
      ∫ w in A, (∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) ∂P := by
  let I := Ioc (s:ℝ) (t:ℝ)
  let ρ := (volume : Measure ℝ).restrict I
  let μ := P.restrict A
  have hρ : IsFiniteMeasure ρ := ⟨by simp [ρ,I,Real.volume_Ioc]⟩
  have hSub : ρ.prod μ ≤ (volume : Measure ℝ).prod P :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hMb (r : ℝ≥0) : AEStronglyMeasurable (M r) P :=
    ((hM.stronglyAdapted r).mono (ℱ.le r)).aestronglyMeasurable
  have hVb (r : ℝ≥0) : AEStronglyMeasurable (V r) P :=
    ((hV r).mono (ℱ.le r)).aestronglyMeasurable
  have hp (r u : ℝ≥0) : Integrable (fun w => V r w * M u w) P := by
    apply (integrable_const (B*L)).mono' ((hVb r).mul (hMb u))
    filter_upwards [hB,hL] with w hw hb
    change ‖V r w * M u w‖ ≤ B * L
    rw [norm_mul]
    exact mul_le_mul (hw r) (hb u) (norm_nonneg _) ((norm_nonneg (V r w)).trans (hw r))
  have hC : ∀ᵐ w ∂μ, ∀ r, ‖a r w‖ ≤ K ∧ ‖M r w‖ ≤ L :=
    ae_restrict_of_ae (by filter_upwards [hK,hL] with w hw hv r; exact ⟨hw r,hv r⟩)
  have hCprod : ∀ᵐ p : ℝ × Ω ∂ρ.prod μ, ∀ r, ‖a r p.2‖ ≤ K ∧ ‖M r p.2‖ ≤ L :=
    (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := μ)).ae hC
  have hFix : Integrable (fun p : ℝ × Ω => a p.1.toNNReal p.2 * M t p.2) (ρ.prod μ) := by
    apply (integrable_const (K*L)).mono'
    · exact (ham.mono_ac hSub.absolutelyContinuous).mul
        ((hMb t).restrict.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := μ)))
    · filter_upwards [hCprod] with p hw
      change ‖a p.1.toNNReal p.2 * M t p.2‖ ≤ K * L
      rw [norm_mul]
      exact mul_le_mul (hw p.1.toNNReal).1 (hw t).2 (norm_nonneg _)
        ((norm_nonneg (a p.1.toNNReal p.2)).trans (hw p.1.toNNReal).1)
  have hRun : Integrable (fun p : ℝ × Ω => a p.1.toNNReal p.2 * M p.1.toNNReal p.2) (ρ.prod μ) := by
    apply (integrable_const (K*L)).mono' ((ham.mul hMm).mono_ac hSub.absolutelyContinuous)
    filter_upwards [hCprod] with p hw
    change ‖a p.1.toNNReal p.2 * M p.1.toNNReal p.2‖ ≤ K * L
    rw [norm_mul]
    exact mul_le_mul (hw p.1.toNNReal).1 (hw p.1.toNNReal).2 (norm_nonneg _)
      ((norm_nonneg (a p.1.toNNReal p.2)).trans (hw p.1.toNNReal).1)
  have hF : (∫ w in A, V s w * M t w ∂P) = ∫ w in A, V s w * M s w ∂P :=
    setIntegral_mul_martingale_eq ℱ M hM hst A hA (V s) (hV s).aestronglyMeasurable (hp s t)
  rw [← hF, ← integral_sub (hp t t).integrableOn (hp s t).integrableOn]
  have hE : (∫ w in A, (V t w * M t w - V s w * M t w) ∂P) =
      ∫ w, (∫ r, a r.toNNReal w * M t w ∂ρ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with w hw
    rw [← sub_mul, hw, integral_mul_const]
  rw [hE]
  calc
    _ = ∫ r, (∫ w, a r.toNNReal w * M t w ∂μ) ∂ρ := (integral_integral_swap hFix).symm
    _ = ∫ r, (∫ w, a r.toNNReal w * M r.toNNReal w ∂μ) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
      have hsR : s ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans hr.1.le)).mpr hr.1.le
      have htR : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hir : Integrable (fun w => a r.toNNReal w * M t w) P := by
        apply (integrable_const (K*L)).mono'
          (((hla r.toNNReal).mono (ℱ.le _)).mul (hMb t))
        filter_upwards [hK,hL] with w hw hv
        change ‖a r.toNNReal w * M t w‖ ≤ K * L
        rw [norm_mul]
        exact mul_le_mul (hw r.toNNReal) (hv t) (norm_nonneg _)
          ((norm_nonneg (a r.toNNReal w)).trans (hw r.toNNReal))
      exact setIntegral_mul_martingale_eq ℱ M hM htR A (ℱ.mono hsR _ hA) (a r.toNNReal)
        (hla r.toNNReal) hir
    _ = _ := integral_integral_swap hRun

end ISDE.Finite
