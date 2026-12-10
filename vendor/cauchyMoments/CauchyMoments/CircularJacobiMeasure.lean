module
public import CauchyMoments.CircularNormalizer
public import CauchyMoments.CayleyWeight
public import CauchyMoments.CayleyHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive circular-Jacobi law against genuine Haar probability

The density is the documented modulus correction |det(I+U)|^(2s)/G(s,N),
with literal printed Gamma normalizer and positive real s. The pointwise
Cayley pullback cancels with the actual endpoint Hermitian density. An
internally proved measurable tilt/pushforward identity then identifies the
actual positive-s Hermitian law with this density against every normalized
Haar measure. The canonical law is a literal density against the already
proved Haar probability; its probability and actual Haar normalization
integrals are proved, rather than built into a definition.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

/-- The positive circular-Jacobi density, with the documented modulus
correction to printed equation (4) and literal printed normalizer (5). -/
@[expose] def circularJacobiDensity (s : ℝ) (N : ℕ) (_hs : 0<s)
    (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
  ‖Matrix.det (1+(U:Matrix (Fin N) (Fin N) ℂ))‖^(2*s)/printedCircularNormalizer s N

theorem circularJacobiDensity_nonneg (s : ℝ) (N : ℕ) (hs : 0<s)
    (U : Matrix.unitaryGroup (Fin N) ℂ) : 0≤circularJacobiDensity s N hs U :=
  div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (printedCircularNormalizer_pos s N (by linarith)).le

theorem continuous_circularJacobiDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    Continuous (circularJacobiDensity s N hs) := by
  have hD : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ‖Matrix.det (1+(U:Matrix (Fin N) (Fin N) ℂ))‖) :=
    (continuous_const.add continuous_subtype_val).matrix_det.norm
  apply Continuous.div_const
  apply hD.rpow_const
  intro U
  right
  linarith

theorem circularJacobiDensity_cayley (s : ℝ) (N : ℕ) (hs : 0<s) (H : HermitianMatrix N) :
    circularJacobiDensity s N hs (hermitianCayley H)=
      printedCauchyMatrixNormalizer 0 N*
        (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re^(-s)/printedCauchyMatrixNormalizer s N := by
  rw [circularJacobiDensity,cayley_modulus_weight,printedCircularNormalizer_eq_matrix_ratio]
  have hF : printedCauchyMatrixNormalizer s N≠0 := (printedCauchyMatrixNormalizer_pos s N hs).ne'
  have h0 : printedCauchyMatrixNormalizer 0 N≠0 := (printedCauchyMatrixNormalizer_zero_pos N).ne'
  have hP : (4:ℝ)^((N:ℝ)*s)≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

theorem hermitianCauchyBaseDensity_mul_circular (s : ℝ) (N : ℕ) (hs : 0<s) (H : HermitianMatrix N) :
    hermitianCauchyBaseDensity N H*circularJacobiDensity s N hs (hermitianCayley H)=
      hermitianCauchyDensity s N hs H := by
  rw [circularJacobiDensity_cayley,hermitianCauchyBaseDensity,hermitianCauchyDensity,
    show -(s+(N:ℝ))=-(N:ℝ)+(-s) by ring,
    Real.rpow_add (det_one_add_sq_re_pos _ H.isHermitian)]
  have hF : printedCauchyMatrixNormalizer s N≠0 := (printedCauchyMatrixNormalizer_pos s N hs).ne'
  have h0 : printedCauchyMatrixNormalizer 0 N≠0 := (printedCauchyMatrixNormalizer_zero_pos N).ne'
  field_simp

/-- The canonical Haar probability has already been identified in CayleyHaar;
this definition is a literal density against that proved Haar measure. -/
@[expose] def circularJacobiMeasure (s : ℝ) (N : ℕ) (hs : 0<s) :
    Measure (Matrix.unitaryGroup (Fin N) ℂ) :=
  (cayleyBaseMeasure N).withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U))

/-- Measurable density tilts commute with actual measure pushforward. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) (μ : Measure α) (w : β → ℝ≥0∞) (hw : Measurable w) :
    Measure.map f (μ.withDensity (fun x => w (f x)))=(Measure.map f μ).withDensity w := by
  apply Measure.ext_of_lintegral
  intro g hg
  calc
    _ = ∫⁻ x,g (f x) ∂μ.withDensity (fun x => w (f x)) := lintegral_map hg hf
    _ = ∫⁻ x,w (f x)*g (f x) ∂μ := by
      simpa only [Function.comp_def,Pi.mul_apply] using
        lintegral_withDensity_eq_lintegral_mul μ (hw.comp hf) (hg.comp hf)
    _ = ∫⁻ y,w y*g y ∂Measure.map f μ := by
      simpa only [Pi.mul_apply] using (lintegral_map (hw.mul hg) hf).symm
    _ = ∫⁻ y,g y ∂(Measure.map f μ).withDensity w := by
      simpa only [Pi.mul_apply] using
        (lintegral_withDensity_eq_lintegral_mul (Measure.map f μ) hw hg).symm

theorem hermitianCauchyMeasure_eq_base_tilt (s : ℝ) (N : ℕ) (hs : 0<s) :
    hermitianCauchyMeasure s N hs=(hermitianCauchyBaseMeasure N).withDensity
      (fun H => ENNReal.ofReal (circularJacobiDensity s N hs (hermitianCayley H))) := by
  have he : (fun H : HermitianMatrix N => ENNReal.ofReal (hermitianCauchyDensity s N hs H))=
      (fun H => ENNReal.ofReal (hermitianCauchyBaseDensity N H))*
        (fun H => ENNReal.ofReal (circularJacobiDensity s N hs (hermitianCayley H))) := by
    funext H
    change ENNReal.ofReal (hermitianCauchyDensity s N hs H)=
      ENNReal.ofReal (hermitianCauchyBaseDensity N H)*
        ENNReal.ofReal (circularJacobiDensity s N hs (hermitianCayley H))
    rw [←ENNReal.ofReal_mul (hermitianCauchyBaseDensity_pos N H).le,
      hermitianCauchyBaseDensity_mul_circular]
  have hw0 : Measurable (fun H : HermitianMatrix N => ENNReal.ofReal (hermitianCauchyBaseDensity N H)) :=
    (continuous_hermitianCauchyBaseDensity N).measurable.ennreal_ofReal
  have hwc : Measurable (fun H : HermitianMatrix N =>
      ENNReal.ofReal (circularJacobiDensity s N hs (hermitianCayley H))) :=
    ((continuous_circularJacobiDensity s N hs).measurable.comp (continuous_hermitianCayley N).measurable).ennreal_ofReal
  rw [hermitianCauchyMeasure,he,withDensity_mul _ hw0 hwc]
  rfl

/-- The literal positive-s matrix law maps to the corrected circular-Jacobi
density against any actual normalized Haar measure. -/
theorem map_hermitianCauchyMeasure_cayley_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    Measure.map hermitianCayley (hermitianCauchyMeasure s N hs)=
      ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U)) := by
  rw [hermitianCauchyMeasure_eq_base_tilt,
    map_withDensity_comp hermitianCayley (continuous_hermitianCayley N).measurable _ _
      (continuous_circularJacobiDensity s N hs).measurable.ennreal_ofReal]
  change (cayleyBaseMeasure N).withDensity _=_
  rw [cayleyBaseMeasure_eq_haarProbability N ν]

theorem map_hermitianCauchyMeasure_cayley (s : ℝ) (N : ℕ) (hs : 0<s) :
    Measure.map hermitianCayley (hermitianCauchyMeasure s N hs)=circularJacobiMeasure s N hs :=
  map_hermitianCauchyMeasure_cayley_haar s N hs (cayleyBaseMeasure N)

instance circularJacobiMeasure_isProbabilityMeasure (s : ℝ) (N : ℕ) (hs : 0<s) :
    IsProbabilityMeasure (circularJacobiMeasure s N hs) := by
  rw [←map_hermitianCauchyMeasure_cayley s N hs]
  infer_instance

theorem measurePreserving_hermitianCayley_circular (s : ℝ) (N : ℕ) (hs : 0<s) :
    MeasurePreserving hermitianCayley (hermitianCauchyMeasure s N hs) (circularJacobiMeasure s N hs) :=
  ⟨(continuous_hermitianCayley N).measurable,map_hermitianCauchyMeasure_cayley s N hs⟩

theorem lintegral_circularJacobiDensity_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    (∫⁻ U,ENNReal.ofReal (circularJacobiDensity s N hs U) ∂ν)=1 := by
  let : IsProbabilityMeasure (ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U))) := by
    rw [←map_hermitianCauchyMeasure_cayley_haar s N hs ν]
    infer_instance
  have hm := measure_univ (μ := ν.withDensity (fun U => ENNReal.ofReal (circularJacobiDensity s N hs U)))
  rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm

theorem integrable_circularJacobiDensity_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    Integrable (circularJacobiDensity s N hs) ν := by
  refine ⟨(continuous_circularJacobiDensity s N hs).measurable.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (circularJacobiDensity_nonneg s N hs))).mpr
  rw [lintegral_circularJacobiDensity_haar s N hs ν]
  exact ENNReal.one_lt_top

theorem integral_circularJacobiDensity_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    (∫ U,circularJacobiDensity s N hs U ∂ν)=1 := by
  have he := ofReal_integral_eq_lintegral_ofReal (integrable_circularJacobiDensity_haar s N hs ν)
    (Filter.Eventually.of_forall (circularJacobiDensity_nonneg s N hs))
  rw [lintegral_circularJacobiDensity_haar s N hs ν] at he
  have hr := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (circularJacobiDensity_nonneg s N hs)),ENNReal.toReal_one] using hr

/-- Actual Haar normalization integral for the corrected circular numerator,
with the source printed Gamma product as its value. -/
theorem integral_circularJacobiWeight_haar (s : ℝ) (N : ℕ) (hs : 0<s)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    (∫ U,‖Matrix.det (1+(U:Matrix (Fin N) (Fin N) ℂ))‖^(2*s) ∂ν)=printedCircularNormalizer s N := by
  have hG : printedCircularNormalizer s N≠0 := (printedCircularNormalizer_pos s N (by linarith)).ne'
  have he : (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ‖Matrix.det (1+(U:Matrix (Fin N) (Fin N) ℂ))‖^(2*s))=
        (fun U => printedCircularNormalizer s N*circularJacobiDensity s N hs U) := by
    funext U
    unfold circularJacobiDensity
    rw [mul_div_cancel₀ _ hG]
  rw [he,integral_const_mul,integral_circularJacobiDensity_haar s N hs ν,mul_one]

end CauchyMoments
end
