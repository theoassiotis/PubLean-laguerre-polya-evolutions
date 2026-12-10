module

public import OV.GammaRootFactorization
public import OV.GammaRootSeparation

/-! # Density of the actual Dixon–Anderson kernel, in residue coordinates -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem measurable_residueDensityReal {N : ℕ} (θ : ℝ) (y : Fin (N + 1) → ℝ) :
    Measurable (residueDensityReal θ y) := by
  have hv : Measurable (fun x : Fin N → ℝ => |(Matrix.vandermonde x).det|) := by
    simp_rw [abs_det_vandermonde]
    apply Finset.measurable_prod
    intro p _
    fun_prop
  unfold residueDensityReal
  apply Measurable.mul
  · exact measurable_const.mul (hv.div_const _)
  · apply Finset.measurable_prod
    intro j _
    fun_prop

theorem lintegral_gammaPDFReal_Ioi (a : ℝ) (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a 1 t) = 1 := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha (by norm_num)
  change (∫⁻ t in Ioi (0 : ℝ), gammaPDF a 1 t) = 1
  have he : gammaMeasure a 1 (Ioi 0) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp (gammaMeasure_ae_pos a)
  exact (withDensity_apply _ measurableSet_Ioi).symm.trans he

/-- Exact integration formula after integrating out the independent radial
Gamma factor. No density or consistency statement has been assumed. -/
theorem lintegral_dixonAndersonKernel_residues {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x.x ∂dixonAndersonKernel N θ hθ y =
      ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal (residueDensityReal θ y.x x) * f x := by
  rw [lintegral_dixonAndersonKernel_augmented θ hθ y hy f hf]
  calc
    _ = ∫⁻ r in GammaRootDomain y,
        ENNReal.ofReal (gammaPDFReal ((N + 1 : ℝ) * θ) 1 (r (Fin.last N))) *
          (ENNReal.ofReal (residueDensityReal θ y.x (fun i => r i.castSucc)) *
            f (fun i : Fin N => r i.castSucc)) := by
      apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
      intro r hr
      dsimp only
      have ht : 0 < r (Fin.last N) := hr.1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), gammaRoot_density_factorization θ hθ y hy r hr,
        ENNReal.ofReal_mul (gammaPDFReal_nonneg (mul_pos (by positivity) hθ) (by norm_num) _), mul_assoc]
    _ = _ := by
      rw [lintegral_gammaRootDomain_separated y
        (fun t => ENNReal.ofReal (gammaPDFReal ((N + 1 : ℝ) * θ) 1 t))
        (fun x => ENNReal.ofReal (residueDensityReal θ y.x x) * f x)
        (measurable_gammaPDFReal _ _).ennreal_ofReal
        ((measurable_residueDensityReal θ y.x).ennreal_ofReal.mul hf),
        lintegral_gammaPDFReal_Ioi _ (mul_pos (by positivity) hθ), one_mul]

/-- Lebesgue density of the actual kernel on root coordinates. The open-gap
restriction has no hidden normalization factor or simplex volume factor. -/
theorem dixonAndersonKernel_density_residues {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    (dixonAndersonKernel N θ hθ y).map Tuple.x =
      ((volume : Measure (Fin N → ℝ)).restrict (OpenGapCoordinates y)).withDensity
        (fun x => ENNReal.ofReal (residueDensityReal θ y.x x)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Tuple.measurable_x,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_residueDensityReal θ y.x).ennreal_ofReal hf]
  exact lintegral_dixonAndersonKernel_residues θ hθ y hy f hf

end OV.Orbital
