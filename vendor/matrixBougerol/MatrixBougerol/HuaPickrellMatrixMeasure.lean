module

public import MatrixBougerol.HuaPickrellIntegrability
public import MatrixBougerol.HuaPickrellMatrixWeight
public import CauchyMoments.WeylIntegration

/-!
# The independently normalized finite Hua–Pickrell matrix law

The literal spectral weight is normalized against independent-entry real
Lebesgue measure, using the proved Weyl formula and eigenvalue integrability.
The law is constructed for every complex parameter with `Re(s)>-1/2`.
It is independent of the stochastic integral in the main theorem.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBougerol.HuaPickrellMatrix

open ChamberDensity HuaPickrellIntegrability

/-- Entry-volume normalizer: the labeled eigenvalue integral times the
entry-coordinate Weyl angular constant. -/
noncomputable def matrixNormalizer (s : ℂ) (N : ℕ) : ℝ :=
  CauchyMoments.cauchyWeylAngularConstant N *
    ∫ x : Fin N → ℝ, eigenvalueWeight s N x

theorem matrixNormalizer_pos (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    0 < matrixNormalizer s N :=
  mul_pos (CauchyMoments.cauchyWeylAngularConstant_pos N)
    (integral_eigenvalueWeight_pos s N hs)

theorem lintegral_matrixWeight (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    (∫⁻ H : CauchyMoments.HermitianMatrix N, ENNReal.ofReal (matrixWeight s N H)
      ∂CauchyMoments.hermitianEntryMeasure N) = ENNReal.ofReal (matrixNormalizer s N) := by
  have hclass : CauchyMoments.HermitianClassFunction
      (fun H : CauchyMoments.HermitianMatrix N => ENNReal.ofReal (matrixWeight s N H)) := by
    intro U H
    dsimp only
    rw [matrixWeight_conjugate]
  rw [CauchyMoments.lintegral_hermitianEntryMeasure_eq_spectral N _
    (measurable_matrixWeight s N).ennreal_ofReal hclass]
  have hbody (x : Fin N → ℝ) :
      ENNReal.ofReal ((CauchyMoments.eigenvalueVandermonde x) ^ 2) *
          ENNReal.ofReal (matrixWeight s N (CauchyMoments.hermitianDiagonal x)) =
        ENNReal.ofReal (eigenvalueWeight s N x) := by
    rw [matrixWeight_diagonal, ← ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  simp_rw [hbody]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eigenvalueWeight s N hs)
    (Filter.Eventually.of_forall (eigenvalueWeight_nonneg s N))]
  exact (ENNReal.ofReal_mul (CauchyMoments.cauchyWeylAngularConstant_pos N).le).symm

theorem integrable_matrixWeight (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Integrable (matrixWeight s N) (CauchyMoments.hermitianEntryMeasure N) := by
  refine ⟨(continuous_matrixWeight s N).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun H => (matrixWeight_pos s N H).le)).mpr
  rw [lintegral_matrixWeight s N hs]
  exact ENNReal.ofReal_lt_top

theorem integral_matrixWeight (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    (∫ H : CauchyMoments.HermitianMatrix N, matrixWeight s N H
      ∂CauchyMoments.hermitianEntryMeasure N) = matrixNormalizer s N := by
  have hnonneg : 0 ≤ ∫ H : CauchyMoments.HermitianMatrix N, matrixWeight s N H
      ∂CauchyMoments.hermitianEntryMeasure N :=
    integral_nonneg (fun H => (matrixWeight_pos s N H).le)
  have he := (ofReal_integral_eq_lintegral_ofReal (integrable_matrixWeight s N hs)
    (Filter.Eventually.of_forall fun H => (matrixWeight_pos s N H).le)).trans
      (lintegral_matrixWeight s N hs)
  simpa only [ENNReal.toReal_ofReal hnonneg,
    ENNReal.toReal_ofReal (matrixNormalizer_pos s N hs).le] using
      congrArg ENNReal.toReal he

/-- Equation (4)'s positive density, interpreted spectrally factor by factor,
on its source parameter domain. -/
noncomputable def matrixDensity (s : ℂ) (N : ℕ) (_hs : (-1 / 2 : ℝ) < s.re)
    (H : CauchyMoments.HermitianMatrix N) : ℝ :=
  matrixWeight s N H / matrixNormalizer s N

theorem matrixDensity_pos (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (H : CauchyMoments.HermitianMatrix N) : 0 < matrixDensity s N hs H :=
  div_pos (matrixWeight_pos s N H) (matrixNormalizer_pos s N hs)

theorem continuous_matrixDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Continuous (matrixDensity s N hs) :=
  (continuous_matrixWeight s N).div_const _

theorem integrable_matrixDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Integrable (matrixDensity s N hs) (CauchyMoments.hermitianEntryMeasure N) :=
  (integrable_matrixWeight s N hs).div_const _

theorem integral_matrixDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    (∫ H : CauchyMoments.HermitianMatrix N, matrixDensity s N hs H
      ∂CauchyMoments.hermitianEntryMeasure N) = 1 := by
  simp only [matrixDensity, integral_div, integral_matrixWeight s N hs,
    div_self (matrixNormalizer_pos s N hs).ne']

theorem matrixDensity_eq_prod (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (H : CauchyMoments.HermitianMatrix N) :
    matrixDensity s N hs H =
      (∏ i : Fin N, scalarWeight s N (H.isHermitian.eigenvalues i)) / matrixNormalizer s N := by
  rw [matrixDensity, matrixWeight_eq_prod]

/-- The actual finite-dimensional Hua–Pickrell law, independently defined by
its density with respect to independent-entry real Lebesgue measure. -/
noncomputable def matrixMeasure (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Measure (CauchyMoments.HermitianMatrix N) :=
  (CauchyMoments.hermitianEntryMeasure N).withDensity
    (fun H => ENNReal.ofReal (matrixDensity s N hs H))

theorem matrixMeasure_univ (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    matrixMeasure s N hs Set.univ = 1 := by
  rw [matrixMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_matrixDensity s N hs)
      (Filter.Eventually.of_forall fun H => (matrixDensity_pos s N hs H).le),
    integral_matrixDensity s N hs, ENNReal.ofReal_one]

instance matrixMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) : IsProbabilityMeasure (matrixMeasure s N hs) where
  measure_univ := matrixMeasure_univ s N hs

theorem matrixMeasure_eq_entryDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    matrixMeasure s N hs =
      (CauchyMoments.hermitianEntryMeasure N).withDensity
        (fun H => ENNReal.ofReal
          ((∏ i : Fin N, scalarWeight s N (H.isHermitian.eigenvalues i)) / matrixNormalizer s N)) := by
  simp only [matrixMeasure, matrixDensity_eq_prod]

/-- The full-space labeled eigenvalue density, with its actual positive
normalizer. The paper's ordered-chamber law is a separate transport step. -/
noncomputable def labeledEigenvalueDensity (s : ℂ) (N : ℕ) (_hs : (-1 / 2 : ℝ) < s.re)
    (x : Fin N → ℝ) : ℝ :=
  eigenvalueWeight s N x / ∫ y : Fin N → ℝ, eigenvalueWeight s N y

theorem labeledEigenvalueDensity_nonneg (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (x : Fin N → ℝ) : 0 ≤ labeledEigenvalueDensity s N hs x :=
  div_nonneg (eigenvalueWeight_nonneg s N x) (integral_eigenvalueWeight_pos s N hs).le

theorem continuous_labeledEigenvalueDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Continuous (labeledEigenvalueDensity s N hs) :=
  (continuous_eigenvalueWeight s N).div_const _

theorem integrable_labeledEigenvalueDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Integrable (labeledEigenvalueDensity s N hs) :=
  (integrable_eigenvalueWeight s N hs).div_const _

theorem integral_labeledEigenvalueDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    (∫ x : Fin N → ℝ, labeledEigenvalueDensity s N hs x) = 1 := by
  simp only [labeledEigenvalueDensity, integral_div,
    div_self (integral_eigenvalueWeight_pos s N hs).ne']

noncomputable def labeledEigenvalueMeasure (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Measure (Fin N → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (labeledEigenvalueDensity s N hs x))

instance labeledEigenvalueMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) : IsProbabilityMeasure (labeledEigenvalueMeasure s N hs) where
  measure_univ := by
    rw [labeledEigenvalueMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_labeledEigenvalueDensity s N hs)
        (Filter.Eventually.of_forall (labeledEigenvalueDensity_nonneg s N hs)),
      integral_labeledEigenvalueDensity s N hs, ENNReal.ofReal_one]

theorem matrixDensity_conjugate (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (H : CauchyMoments.HermitianMatrix N) :
    matrixDensity s N hs (CauchyMoments.hermitianConjugate U H) = matrixDensity s N hs H := by
  rw [matrixDensity, matrixDensity, matrixWeight_conjugate]

theorem angular_mul_diagonal_density (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (x : Fin N → ℝ) :
    CauchyMoments.cauchyWeylAngularConstant N *
        (CauchyMoments.eigenvalueVandermonde x) ^ 2 *
        matrixDensity s N hs (CauchyMoments.hermitianDiagonal x) =
      labeledEigenvalueDensity s N hs x := by
  rw [matrixDensity, matrixWeight_diagonal, labeledEigenvalueDensity, matrixNormalizer,
    eigenvalueWeight]
  change CauchyMoments.cauchyWeylAngularConstant N * ChamberDensity.vandermonde x ^ 2 *
      ((∏ i : Fin N, scalarWeight s N (x i)) /
        (CauchyMoments.cauchyWeylAngularConstant N * ∫ y : Fin N → ℝ, eigenvalueWeight s N y)) = _
  field_simp [(CauchyMoments.cauchyWeylAngularConstant_pos N).ne',
    (integral_eigenvalueWeight_pos s N hs).ne']

/-- Arbitrary measurable nonnegative conjugacy-class tests have the same
integral under the matrix law and its normalized labeled eigenvalue law. -/
theorem lintegral_matrixMeasure_class (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (F : CauchyMoments.HermitianMatrix N → ℝ≥0∞)
    (hF : Measurable F) (hclass : CauchyMoments.HermitianClassFunction F) :
    (∫⁻ H, F H ∂matrixMeasure s N hs) =
      ∫⁻ x : Fin N → ℝ, F (CauchyMoments.hermitianDiagonal x)
        ∂labeledEigenvalueMeasure s N hs := by
  have hd := (continuous_matrixDensity s N hs).measurable.ennreal_ofReal
  let G : CauchyMoments.HermitianMatrix N → ℝ≥0∞ :=
    fun H => ENNReal.ofReal (matrixDensity s N hs H) * F H
  have hG : Measurable G := hd.mul hF
  have hcG : CauchyMoments.HermitianClassFunction G := by
    intro U H
    dsimp only [G]
    rw [matrixDensity_conjugate, hclass U H]
  rw [matrixMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hF]
  change (∫⁻ H, G H ∂CauchyMoments.hermitianEntryMeasure N) = _
  rw [CauchyMoments.lintegral_hermitianEntryMeasure_eq_spectral N G hG hcG]
  have hFD : Measurable (fun x : Fin N → ℝ => F (CauchyMoments.hermitianDiagonal x)) :=
    hF.comp (CauchyMoments.measurable_hermitianDiagonal N)
  rw [labeledEigenvalueMeasure, lintegral_withDensity_eq_lintegral_mul _
    (continuous_labeledEigenvalueDensity s N hs).measurable.ennreal_ofReal hFD]
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro x
  dsimp only [G, Pi.mul_apply]
  have he := congrArg ENNReal.ofReal (angular_mul_diagonal_density s N hs x)
  rw [ENNReal.ofReal_mul (mul_nonneg (CauchyMoments.cauchyWeylAngularConstant_pos N).le
      (sq_nonneg _)),
    ENNReal.ofReal_mul (CauchyMoments.cauchyWeylAngularConstant_pos N).le] at he
  rw [← mul_assoc, ← mul_assoc, he]

theorem map_matrixMeasure_classStatistic {β : Type*} [MeasurableSpace β]
    (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (f : CauchyMoments.HermitianMatrix N → β)
    (hf : Measurable f) (hclass : CauchyMoments.HermitianClassFunction f) :
    (matrixMeasure s N hs).map f =
      (labeledEigenvalueMeasure s N hs).map
        (fun x : Fin N → ℝ => f (CauchyMoments.hermitianDiagonal x)) := by
  have hdiag : Measurable (fun x : Fin N → ℝ => f (CauchyMoments.hermitianDiagonal x)) :=
    hf.comp (CauchyMoments.measurable_hermitianDiagonal N)
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hdiag hS]
  let G : CauchyMoments.HermitianMatrix N → ℝ≥0∞ := fun H => S.indicator (fun _ => 1) (f H)
  have hG : Measurable G := (measurable_const.indicator hS).comp hf
  have hcG : CauchyMoments.HermitianClassFunction G := by
    intro U H
    dsimp only [G]
    rw [hclass U H]
  have hi := lintegral_matrixMeasure_class s N hs G hG hcG
  rw [← lintegral_indicator_one (hf hS), ← lintegral_indicator_one (hdiag hS)]
  exact hi

end MatrixBougerol.HuaPickrellMatrix
