module

public import OV.InverseLaguerreAdjacentIntegral
public import OV.EnsembleSimpleRows

/-! # Tonelli composition for the actual interlacing kernel

The density is known at simple top rows. This file turns that almost-everywhere
formula into a density of the composed measure on raw lower coordinates.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

/-- Extension of the open-gap density by zero to all lower coordinates. -/
noncomputable def openInterlacingDensity {N : ℕ} (θ : ℝ)
    (y : Tuple (N + 1)) (x : Fin N → ℝ) : ℝ≥0∞ :=
  (OpenGapCoordinates y).indicator (fun x => ENNReal.ofReal (dixonAndersonDensityReal θ y.x x)) x

theorem measurable_openInterlacingDensity (N : ℕ) (θ : ℝ) :
    Measurable (Function.uncurry (@openInterlacingDensity N θ)) := by
  have hs : MeasurableSet {p : Tuple (N + 1) × (Fin N → ℝ) |
      p.2 ∈ OpenGapCoordinates p.1} := by
    change MeasurableSet {p : Tuple (N + 1) × (Fin N → ℝ) |
      ∀ i, p.2 i < p.1.x i.castSucc ∧ p.1.x i.succ < p.2 i}
    simp only [ofPred_forall, ofPred_and]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      ((Tuple.measurable_entry i.castSucc).comp measurable_fst)).inter
      (measurableSet_lt ((Tuple.measurable_entry i.succ).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd))
  have hd : Measurable (fun p : Tuple (N + 1) × (Fin N → ℝ) =>
      ENNReal.ofReal (dixonAndersonDensityReal θ p.1.x p.2)) := by
    unfold dixonAndersonDensityReal
    simp_rw [abs_det_vandermonde]
    have hx : Measurable (fun p : Tuple (N + 1) × (Fin N → ℝ) => p.1.x) :=
      Tuple.measurable_x.comp measurable_fst
    fun_prop
  exact hd.piecewise hs measurable_const

theorem dixonAndersonKernel_density_open {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    (dixonAndersonKernel N θ hθ y).map Tuple.x =
      (volume : Measure (Fin N → ℝ)).withDensity (openInterlacingDensity θ y) := by
  rw [dixonAndersonKernel_density θ hθ y hy, ← open_closed_gap_restrict,
    ← withDensity_indicator (isOpen_openGapCoordinates y).measurableSet]
  rfl

/-- Density of an actual composed orbital law. Only simplicity of the top row
almost everywhere is required; the top measure may be any s-finite measure. -/
theorem dixonAnderson_comp_density {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Tuple (N + 1))) [SFinite μ]
    (hμ : ∀ᵐ y ∂μ, StrictAnti y.x) :
    (dixonAndersonKernel N θ hθ ∘ₘ μ).map Tuple.x =
      (volume : Measure (Fin N → ℝ)).withDensity
        (fun x => ∫⁻ y, openInterlacingDensity θ y x ∂μ) := by
  have hd := measurable_openInterlacingDensity N θ
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Tuple.measurable_x]
  change (∫⁻ x, f x.x ∂(μ.bind (dixonAndersonKernel N θ hθ))) = _
  have hfx : Measurable (fun x : Tuple N => f x.x) := hf.comp Tuple.measurable_x
  rw [Measure.lintegral_bind (m := μ) (μ := dixonAndersonKernel N θ hθ)
    (f := fun x : Tuple N => f x.x) (dixonAndersonKernel N θ hθ).aemeasurable hfx.aemeasurable]
  calc
    _ = ∫⁻ y, ∫⁻ x, openInterlacingDensity θ y x * f x ∂volume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ] with y hy
      rw [← lintegral_map hf Tuple.measurable_x, dixonAndersonKernel_density_open θ hθ y hy]
      have hdy : Measurable (openInterlacingDensity θ y) := hd.comp measurable_prodMk_left
      exact lintegral_withDensity_eq_lintegral_mul _ hdy hf
    _ = ∫⁻ x, (∫⁻ y, openInterlacingDensity θ y x ∂μ) * f x ∂volume := by
      rw [lintegral_lintegral_swap ((hd.mul (hf.comp measurable_snd)).aemeasurable)]
      apply lintegral_congr
      intro x
      exact lintegral_mul_const (f x) (hd.comp measurable_prodMk_right)
    _ = _ := by
      exact (lintegral_withDensity_eq_lintegral_mul _ hd.lintegral_prod_left hf).symm

end OV.Orbital
