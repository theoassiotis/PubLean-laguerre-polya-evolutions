import ISDE.Intertwiners.PositivePureMatrixModel
import OrbitalBeta.Foundations.DirichletWeights

/-! Almost-sure absolute convergence of the positive Gaussian rank-one series. -/

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ISDE

open OV.MatrixModel OrbitalBeta.Foundations

theorem lintegral_sq_positiveStandardComplexGaussian :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂positiveStandardComplexGaussian = 1 := by
  rw [← lintegral_map (μ := positiveStandardComplexGaussian)
      (f := ENNReal.ofReal) measurable_id.ennreal_ofReal (g := fun z => ‖z‖ ^ 2) (by fun_prop),
    positiveStandardComplexGaussian_map_sq, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_id_gammaMeasure zero_lt_one zero_lt_one)
      ((gammaMeasure_ae_pos 1 1).mono fun _ hx => hx.le),
    integral_id_normalized_gammaMeasure zero_lt_one, ENNReal.ofReal_one]

theorem lintegral_positiveGaussianEntry_sq {ι : Type*} (m : ℕ) (i : ι) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ m i‖ ^ 2) ∂positiveGaussianArrayLaw ι = 1 := by
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) := by fun_prop
  change (∫⁻ ξ, (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) (ξ m i)
    ∂positiveGaussianArrayLaw ι) = _
  rw [← lintegral_map hm (measurable_positiveGaussianEntry m i),
    positiveGaussianArrayLaw_map_eval, lintegral_sq_positiveStandardComplexGaussian]

/-- Tonelli for summably weighted nonnegative random variables of mean one. -/
theorem ae_summable_positiveWeights {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : OmegaPlus) (Y : ℕ → X → ℝ)
    (hm : ∀ m, Measurable (Y m)) (hn : ∀ᵐ ξ ∂μ, ∀ m, 0 ≤ Y m ξ)
    (hi : ∀ m, (∫⁻ ξ, ENNReal.ofReal (Y m ξ) ∂μ) = 1) :
    ∀ᵐ ξ ∂μ, Summable (fun m => (particles w).val m * Y m ξ) := by
  have hmeas (m : ℕ) : Measurable (fun ξ =>
      ENNReal.ofReal ((particles w).val m * Y m ξ)) :=
    (measurable_const.mul (hm m)).ennreal_ofReal
  have hfin : (∫⁻ ξ, ∑' m, ENNReal.ofReal ((particles w).val m * Y m ξ) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun m => (hmeas m).aemeasurable)]
    simp_rw [ENNReal.ofReal_mul ((particles w).property.2 _),
      lintegral_const_mul _ (hm _).ennreal_ofReal, hi, mul_one]
    exact (summable_particles w).tsum_ofReal_ne_top
  have he := ae_lt_top' (AEMeasurable.tsum (fun m => (hmeas m).aemeasurable)) hfin
  filter_upwards [he, hn] with ξ hξ hnonneg
  have hnorm (m : ℕ) : ‖(particles w).val m * Y m ξ‖ = (particles w).val m * Y m ξ :=
    Real.norm_of_nonneg (mul_nonneg ((particles w).property.2 m) (hnonneg m))
  have ht : (∑' m, ‖(particles w).val m * Y m ξ‖ₑ) ≠ ∞ := by
    simpa only [← ofReal_norm, hnorm] using hξ.ne
  simpa only [hnorm] using tsum_enorm_ne_top_iff_summable_norm.1 ht

set_option maxHeartbeats 600000 in
/-- Each weighted sum of squared coordinates is almost surely summable. -/
theorem ae_summable_positiveGaussianEntry_sq (ι : Type*) [Countable ι] (w : OmegaPlus) :
    ∀ᵐ ξ ∂positiveGaussianArrayLaw ι, ∀ i : ι,
      Summable (fun m => (particles w).val m * ‖ξ m i‖ ^ 2) := by
  rw [ae_all_iff]
  intro i
  exact ae_summable_positiveWeights (positiveGaussianArrayLaw ι) w (fun m ξ => ‖ξ m i‖ ^ 2)
    (fun m => (measurable_positiveGaussianEntry m i).norm.pow_const 2)
    (ae_of_all _ fun _ _ => sq_nonneg _) (fun m => lintegral_positiveGaussianEntry_sq m i)

/-- All matrix entries share a probability-one event of absolute convergence. -/
theorem ae_summable_positivePureRankOneTerm (ι : Type*) [Countable ι] (w : OmegaPlus) :
    ∀ᵐ ξ ∂positiveGaussianArrayLaw ι, ∀ i j : ι,
      Summable (fun m => ‖positivePureRankOneTerm w ξ m i j‖) := by
  filter_upwards [ae_summable_positiveGaussianEntry_sq ι w] with ξ hξ i j
  have hs := ((hξ i).add (hξ j)).div_const 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs
  rw [positivePureRankOneTerm, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ((particles w).property.2 m), norm_star]
  have hab : ‖ξ m i‖ * ‖ξ m j‖ ≤ (‖ξ m i‖ ^ 2 + ‖ξ m j‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖ξ m i‖ - ‖ξ m j‖)]
  calc
    _ ≤ (particles w).val m * ((‖ξ m i‖ ^ 2 + ‖ξ m j‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hab ((particles w).property.2 m)
    _ = _ := by ring

/-- The actual partial sums in their source order converge in every entry
simultaneously, with the residual scalar diagonal fixed throughout. -/
theorem ae_tendsto_positivePureMatrix_partial (w : OmegaPlus) :
    ∀ᵐ ξ ∂positiveGaussianArrayLaw ℕ, ∀ i j : ℕ,
      Tendsto (fun n => (if i = j then (positivePureResidualMass w : ℂ) else 0) +
        ∑ m ∈ Finset.range n, positivePureRankOneTerm w ξ m i j) atTop
        (𝓝 ((positivePureMatrix w ξ).val i j)) := by
  filter_upwards [ae_summable_positivePureRankOneTerm ℕ w] with ξ hξ i j
  exact ((hξ i j).of_norm.hasSum.tendsto_sum_nat).const_add _

end ISDE
