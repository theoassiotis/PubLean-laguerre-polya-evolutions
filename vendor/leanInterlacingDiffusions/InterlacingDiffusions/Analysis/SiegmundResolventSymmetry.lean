module

public import InterlacingDiffusions.Analysis.SiegmundResolventThreshold
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Fubini and the weighted symmetry convention for the Lebesgue resolvent
density. The dual integral is taken against the full resolvent law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function

namespace InterlacingDiffusions

/-- The speed primitive of the resolvent action equals the speed-weighted
pairing against the original left cumulative, using the Lebesgue density
symmetry. The joint integrability for Fubini follows from the row mass bound
and local compact integrability of the test. -/
theorem speed_primitive_resolvent_density_swap {I : Set ℝ} (hI : IsOpen I)
    (m f : ℝ → ℝ) (hm : ContinuousOn m I) (hf : ContinuousOn f I)
    (hfK : HasCompactSupport f) (hK : tsupport f ⊆ I)
    (r : ℝ → ℝ → ℝ) (hrm : Measurable (uncurry r))
    (hr0 : ∀ u ∈ I, ∀ v ∈ I, 0 ≤ r u v)
    (hrI : ∀ u ∈ I, IntegrableOn (r u) I)
    {M : ℝ} (hrB : ∀ u ∈ I, (∫ v in I, r u v) ≤ M)
    (hSymm : ∀ u ∈ I, ∀ v ∈ I, m u * r u v = m v * r v u)
    (y : ℝ) :
    (∫ u in I, m u * f u * (∫ v in I ∩ Iic y, r u v)) =
      speedCumulative I m (fun v => ∫ u in I, r v u * f u) y := by
  let B : ℝ → ℝ := fun u => m u * f u
  let J := I ∩ Iic y
  let μ : Measure ℝ := volume.restrict I
  let η : Measure ℝ := volume.restrict J
  let F : ℝ → ℝ → ℝ := fun u v => B u * r u v
  have hmeasI : MeasurableSet I := hI.measurableSet
  have hmeasJ : MeasurableSet J := hmeasI.inter measurableSet_Iic
  have hsub : J ⊆ I := inter_subset_left
  have hBi : Integrable B volume := by
    have hBK : IntegrableOn B (tsupport f) :=
      ((hm.mul hf).mono hK).integrableOn_compact hfK
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport f) ?_).mp hBK
    intro z hz
    apply subset_tsupport
    intro hz0
    exact hz (by simp [B, hz0])
  have hFm : AEStronglyMeasurable (uncurry F) (μ.prod η) :=
    ((hBi.aestronglyMeasurable.mono_measure Measure.restrict_le_self).comp_fst
      |>.mul hrm.aestronglyMeasurable)
  have hFi : Integrable (uncurry F) (μ.prod η) := by
    apply (integrable_prod_iff hFm).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem hmeasI] with u hu
      exact ((hrI u hu).mono_set hsub).const_mul (B u)
    · apply ((hBi.norm.mul_const M).mono_measure Measure.restrict_le_self).mono'
        hFm.norm.integral_prod_right'
      filter_upwards [ae_restrict_mem hmeasI] with u hu
      have hr0' : ∀ᵐ v ∂η, 0 ≤ r u v :=
        (ae_restrict_mem hmeasJ).mono fun v hv => hr0 u hu v (hsub hv)
      have h₁ : (∫ v, ‖F u v‖ ∂η) = ‖B u‖ * (∫ v, r u v ∂η) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hr0'] with v hv
        simp only [F, norm_mul, Real.norm_of_nonneg hv]
      have h₂ : (∫ v, r u v ∂η) ≤ M := by
        apply le_trans _ (hrB u hu)
        apply setIntegral_mono_set (hrI u hu)
        · exact (ae_restrict_mem hmeasI).mono (fun v hv => hr0 u hu v hv)
        · exact Eventually.of_forall hsub
      change ‖∫ v, ‖F u v‖ ∂η‖ ≤ ‖B u‖ * M
      rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg (F u v)), h₁]
      exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
  calc
    (∫ u in I, m u * f u * (∫ v in J, r u v)) =
        ∫ u, (∫ v, F u v ∂η) ∂μ := by simp only [F, B, μ, η, integral_const_mul]
    _ = ∫ v, (∫ u, F u v ∂μ) ∂η := integral_integral_swap hFi
    _ = speedCumulative I m (fun v => ∫ u in I, r v u * f u) y := by
      change (∫ v, (∫ u, F u v ∂μ) ∂η) = ∫ v, m v * (∫ u, r v u * f u ∂μ) ∂η
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hmeasJ] with v hv
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hmeasI] with u hu
      change m u * f u * r u v = m v * (r v u * f u)
      rw [mul_right_comm, hSymm u hu v (hsub hv), mul_assoc]

/-- Full dual cumulative resolvent identity from actual compact-test
intertwining and Lebesgue speed symmetry. The original left cumulative is
supplied by the displayed interior density integral. This hypothesis makes
any original left endpoint mass convention explicit. -/
theorem cumulative_eq_of_resolvent_density_intertwining {I : Set ℝ} (hI : IsOpen I)
    {x : ℝ} (hx : x ∈ I) (y : ℝ)
    (m : ℝ → ℝ) (hm : ContinuousOn m I) (hm0 : ∀ z ∈ I, 0 < m z)
    (r : ℝ → ℝ → ℝ) (hrm : Measurable (uncurry r))
    (hr0 : ∀ u ∈ I, ∀ v ∈ I, 0 ≤ r u v)
    (hrI : ∀ u ∈ I, IntegrableOn (r u) I) {M : ℝ}
    (hrB : ∀ u ∈ I, (∫ v in I, r u v) ≤ M)
    (hSymm : ∀ u ∈ I, ∀ v ∈ I, m u * r u v = m v * r v u)
    (hA : ContinuousOn (fun u => ∫ v in I ∩ Iic y, r u v) I)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hTest : ∀ f : ℝ → ℝ, ContinuousOn f I → HasCompactSupport f → tsupport f ⊆ I →
      speedCumulative I m (fun v => ∫ u in I, r v u * f u) y =
        ∫ w, speedCumulative I m f w ∂ν) :
    (∫ v in I ∩ Iic y, r x v) = ν.real (Ici x) := by
  apply cumulative_eq_of_speed_primitive_tests hI hx m _ hm hm0 hA ν
  intro f hf hfK hK
  exact (speed_primitive_resolvent_density_swap hI m f hm hf hfK hK r hrm
    hr0 hrI hrB hSymm y).trans (hTest f hf hfK hK)

end InterlacingDiffusions
