module
public import CauchyMoments.HermitianSpectralMeasure
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Endpoint normalization for the base determinant law

The positive-parameter matrix normalization extends to s=0 by monotone
convergence along s_m=1/(m+1). The determinant is at least one, giving
monotone weights; the printed Gamma normalizer is continuous and positive
at zero. The literal endpoint density is consequently a probability law.
Identifying its Cayley pushforward with Haar measure is a separate result.
-/

public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace CauchyMoments

theorem continuous_hermitianDeterminantWeight (s : ℝ) (N : ℕ) :
    Continuous (fun H : HermitianMatrix N =>
      hermitianDeterminantWeight s (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian) := by
  have hM : Continuous (fun H : HermitianMatrix N =>
      (1:Matrix (Fin N) (Fin N) ℂ)+(H:Matrix (Fin N) (Fin N) ℂ)^2) :=
    continuous_const.add (continuous_subtype_val.pow 2)
  have hD : Continuous (fun H : HermitianMatrix N =>
      (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re) :=
    Complex.continuous_re.comp hM.matrix_det
  apply hD.rpow_const
  intro H
  left
  exact (det_one_add_sq_re_pos _ H.isHermitian).ne'

theorem one_le_det_one_add_sq_re {N : ℕ} (H : HermitianMatrix N) :
    1 ≤ (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re := by
  rw [det_one_add_sq_of_isHermitian _ H.isHermitian,Complex.ofReal_re]
  exact Finset.one_le_prod₀ (fun i _ => by nlinarith [sq_nonneg (H.isHermitian.eigenvalues i)])

theorem lintegral_hermitianDeterminantWeight (s : ℝ) (N : ℕ) (hs : 0<s) :
    (∫⁻ H : HermitianMatrix N,ENNReal.ofReal
      (hermitianDeterminantWeight s (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian)
        ∂hermitianEntryMeasure N)=ENNReal.ofReal (printedCauchyMatrixNormalizer s N) := by
  have he : (fun H : HermitianMatrix N => ENNReal.ofReal
      (hermitianDeterminantWeight s (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian))=
      (fun H => ENNReal.ofReal (printedCauchyMatrixNormalizer s N)*
        ENNReal.ofReal (hermitianCauchyDensity s N hs H)) := by
    funext H
    rw [←ENNReal.ofReal_mul (printedCauchyMatrixNormalizer_pos s N hs).le]
    congr 1
    unfold hermitianCauchyDensity hermitianDeterminantWeight
    rw [mul_div_cancel₀ _ (printedCauchyMatrixNormalizer_pos s N hs).ne']
  rw [he,lintegral_const_mul _ (continuous_hermitianCauchyDensity s N hs).measurable.ennreal_ofReal]
  have hm := hermitianCauchyMeasure_mass s N hs
  rw [hermitianCauchyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  rw [hm,mul_one]

theorem continuousAt_printedCauchyMatrixNormalizer_zero (N : ℕ) :
    ContinuousAt (fun s : ℝ => printedCauchyMatrixNormalizer s N) 0 := by
  unfold printedCauchyMatrixNormalizer
  apply tendsto_finsetProd
  intro j _
  have hg : ContinuousAt Real.Gamma ((j+1:ℕ):ℝ) :=
    (Real.differentiableAt_Gamma (fun m => by
      have hp : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
      have hm : (0:ℝ)≤(m:ℝ) := Nat.cast_nonneg m
      linarith)).continuousAt
  have harg₁ : ContinuousAt (fun s : ℝ => 2*s+((j+1:ℕ):ℝ)) 0 := by fun_prop
  have harg₂ : ContinuousAt (fun s : ℝ => s+((j+1:ℕ):ℝ)) 0 := by fun_prop
  have hG₁ : ContinuousAt (fun s : ℝ => Real.Gamma (2*s+((j+1:ℕ):ℝ))) 0 := by
    exact (show ContinuousAt Real.Gamma (2*0+((j+1:ℕ):ℝ)) by simpa using hg).comp (f := fun s : ℝ => 2*s+((j+1:ℕ):ℝ)) harg₁
  have hG₂ : ContinuousAt (fun s : ℝ => Real.Gamma (s+((j+1:ℕ):ℝ))) 0 := by
    exact (show ContinuousAt Real.Gamma (0+((j+1:ℕ):ℝ)) by simpa using hg).comp (f := fun s : ℝ => s+((j+1:ℕ):ℝ)) harg₂
  apply (continuousAt_const.mul hG₁).div
  · apply ContinuousAt.mul
    · exact ContinuousAt.rpow continuousAt_const (by fun_prop) (by norm_num)
    · exact hG₂.pow 2
  · exact mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' (pow_ne_zero 2
      (Real.Gamma_pos_of_pos (by positivity)).ne')

theorem printedCauchyMatrixNormalizer_zero_pos (N : ℕ) :
    0<printedCauchyMatrixNormalizer 0 N := by
  unfold printedCauchyMatrixNormalizer
  apply Finset.prod_pos
  intro j _
  apply div_pos
  · exact mul_pos (pow_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos
      (Real.Gamma_pos_of_pos (by positivity)))

/-- The source determinant normalization also holds at the Haar base parameter
s=0, proved by monotone convergence from the strictly positive parameter laws. -/
theorem lintegral_hermitianDeterminantWeight_zero (N : ℕ) :
    (∫⁻ H : HermitianMatrix N,ENNReal.ofReal
      (hermitianDeterminantWeight 0 (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian)
        ∂hermitianEntryMeasure N)=ENNReal.ofReal (printedCauchyMatrixNormalizer 0 N) := by
  let eps : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  have heps : ∀ m,0<eps m := fun m => by dsimp [eps]; positivity
  have ht : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := hermitianEntryMeasure N)
    (f := fun m H => ENNReal.ofReal
      (hermitianDeterminantWeight (eps m) (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian))
    (F := fun H => ENNReal.ofReal
      (hermitianDeterminantWeight 0 (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian))
    (fun m => (continuous_hermitianDeterminantWeight (eps m) N).measurable.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall (fun H m n hmn => by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le (one_le_det_one_add_sq_re H)
      have hmn' : (m:ℝ)+1≤(n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hi : eps n≤eps m := one_div_le_one_div_of_le (by positivity) hmn'
      linarith))
    (Eventually.of_forall (fun H => by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      apply Tendsto.rpow tendsto_const_nhds
        (show Tendsto (fun m => -(eps m+(N:ℝ))) atTop (𝓝 (-(0+(N:ℝ)))) from
          (ht.add_const _).neg)
      exact Or.inl (det_one_add_sq_re_pos _ H.isHermitian).ne'))
  have hi : Tendsto (fun m => ENNReal.ofReal (printedCauchyMatrixNormalizer (eps m) N))
      atTop (𝓝 (ENNReal.ofReal (printedCauchyMatrixNormalizer 0 N))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuousAt_printedCauchyMatrixNormalizer_zero N).tendsto.comp ht)
  simp_rw [lintegral_hermitianDeterminantWeight _ N (heps _)] at hlim
  exact tendsto_nhds_unique hlim hi

/-- The literal s=0 determinant density; it is used to establish, rather than
assume, the base Cayley/Haar law. -/
@[expose] def hermitianCauchyBaseDensity (N : ℕ) (H : HermitianMatrix N) : ℝ :=
  (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re^(-(N:ℝ)) /
    printedCauchyMatrixNormalizer 0 N

theorem hermitianCauchyBaseDensity_pos (N : ℕ) (H : HermitianMatrix N) :
    0<hermitianCauchyBaseDensity N H :=
  div_pos (Real.rpow_pos_of_pos (det_one_add_sq_re_pos _ H.isHermitian) _)
    (printedCauchyMatrixNormalizer_zero_pos N)

theorem continuous_hermitianCauchyBaseDensity (N : ℕ) :
    Continuous (hermitianCauchyBaseDensity N) := by
  unfold hermitianCauchyBaseDensity
  simpa only [hermitianDeterminantWeight,zero_add] using
    (continuous_hermitianDeterminantWeight 0 N).div_const (printedCauchyMatrixNormalizer 0 N)

theorem lintegral_hermitianCauchyBaseDensity (N : ℕ) :
    (∫⁻ H,ENNReal.ofReal (hermitianCauchyBaseDensity N H) ∂hermitianEntryMeasure N)=1 := by
  have he : (fun H => ENNReal.ofReal (hermitianCauchyBaseDensity N H))=
      (fun H : HermitianMatrix N => ENNReal.ofReal
        (hermitianDeterminantWeight 0 (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian)*
          (ENNReal.ofReal (printedCauchyMatrixNormalizer 0 N))⁻¹) := by
    funext H
    change ENNReal.ofReal ((Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re^(-(N:ℝ)) /
      printedCauchyMatrixNormalizer 0 N)=_
    rw [ENNReal.ofReal_div_of_pos (printedCauchyMatrixNormalizer_zero_pos N),div_eq_mul_inv]
    simp only [hermitianDeterminantWeight,zero_add]
  rw [he,lintegral_mul_const _ (continuous_hermitianDeterminantWeight 0 N).measurable.ennreal_ofReal,
    lintegral_hermitianDeterminantWeight_zero,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (printedCauchyMatrixNormalizer_zero_pos N))
      ENNReal.ofReal_ne_top]

@[expose] def hermitianCauchyBaseMeasure (N : ℕ) : Measure (HermitianMatrix N) :=
  (hermitianEntryMeasure N).withDensity (fun H => ENNReal.ofReal (hermitianCauchyBaseDensity N H))

instance hermitianCauchyBaseMeasure_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (hermitianCauchyBaseMeasure N) where
  measure_univ := by
    rw [hermitianCauchyBaseMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      lintegral_hermitianCauchyBaseDensity]

end CauchyMoments
end
