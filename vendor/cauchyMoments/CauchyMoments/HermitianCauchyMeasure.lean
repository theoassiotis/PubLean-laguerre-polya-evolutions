module
public import CauchyMoments.CauchyEigenvalueMoment
public import CauchyMoments.HermitianCoordinates
public import CauchyMoments.HermitianSpectralFunctions
public import CauchyMoments.CauchyEnsembleNormalization
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The literal Hermitian Cauchy measure and its size-one spectral bridge

The matrix density is the source determinant functional-calculus density,
with the printed Gamma-product normalizer and explicit entry-coordinate
Lebesgue measure. Its spectral formula and continuity hold in every size.
No probability normalization or spectral pushforward is asserted for general
size: those require global Weyl integration.

For size one, the actual eigenvalue map is a measure-preserving real
coordinate equivalence. The normalized matrix law, its exact spectral
pushforward, arbitrary-test integral transport and integrable trace moment
identity are all proved here. The existing labeled eigenvalue density is also
packaged as a probability measure in every size.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal
namespace CauchyMoments

/-- Literal determinant density from source equation (1), using the printed
normalizer (2) and the explicitly chosen entry-coordinate Lebesgue measure. -/
@[expose] def hermitianCauchyDensity (s : ℝ) (N : ℕ) (_hs : 0<s)
    (H : HermitianMatrix N) : ℝ :=
  (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re^(-(s+(N:ℝ))) /
    printedCauchyMatrixNormalizer s N

theorem hermitianCauchyDensity_eq_matrixPower (s : ℝ) (N : ℕ) (hs : 0<s)
    (H : HermitianMatrix N) :
    hermitianCauchyDensity s N hs H=
      (Matrix.det (cfc (fun x : ℝ => x^(-s-(N:ℝ)))
        (1+(H : Matrix (Fin N) (Fin N) ℂ)^2))).re / printedCauchyMatrixNormalizer s N := by
  rw [det_cauchy_matrixPower_of_isHermitian s _ H.isHermitian]
  rfl

theorem hermitianCauchyDensity_pos (s : ℝ) (N : ℕ) (hs : 0<s) (H : HermitianMatrix N) :
    0<hermitianCauchyDensity s N hs H := by
  exact div_pos (hermitianDeterminantWeight_pos s _ H.isHermitian)
    (printedCauchyMatrixNormalizer_pos s N hs)

theorem hermitianCauchyDensity_spectral (s : ℝ) (N : ℕ) (hs : 0<s) (H : HermitianMatrix N) :
    hermitianCauchyDensity s N hs H =
      (∏ i : Fin N,cauchyWeight (s+(N:ℝ)) (H.isHermitian.eigenvalues i)) /
        printedCauchyMatrixNormalizer s N := by
  change hermitianDeterminantWeight s _ H.isHermitian / _ = _
  rw [hermitianDeterminantWeight_eq_prod]

theorem continuous_hermitianCauchyDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    Continuous (hermitianCauchyDensity s N hs) := by
  have hM : Continuous (fun H : HermitianMatrix N =>
      (1:Matrix (Fin N) (Fin N) ℂ)+(H:Matrix (Fin N) (Fin N) ℂ)^2) :=
    continuous_const.add (continuous_subtype_val.pow 2)
  have hD : Continuous (fun H : HermitianMatrix N =>
      (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re) :=
    Complex.continuous_re.comp hM.matrix_det
  apply Continuous.div_const
  apply hD.rpow_const
  intro H
  left
  exact (det_one_add_sq_re_pos _ H.isHermitian).ne'

/-- The literal matrix measure. Probability normalization for general N is a
separate theorem, requiring the actual spectral integration argument. -/
@[expose] def hermitianCauchyMeasure (s : ℝ) (N : ℕ) (hs : 0<s) : Measure (HermitianMatrix N) :=
  (hermitianEntryMeasure N).withDensity (fun H => ENNReal.ofReal (hermitianCauchyDensity s N hs H))

theorem integral_hermitianCauchyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (f : HermitianMatrix N → E) :
    (∫ H,f H ∂hermitianCauchyMeasure s N hs) =
      ∫ H,hermitianCauchyDensity s N hs H • f H ∂hermitianEntryMeasure N := by
  unfold hermitianCauchyMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((continuous_hermitianCauchyDensity s N hs).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun H => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hermitianCauchyDensity_pos s N hs _).le]

/-- The existing normalized labeled eigenvalue density as a measure. -/
@[expose] def cauchyEigenvalueMeasure (s : ℝ) (N : ℕ) (hs : 0<s) :
    Measure (Fin N → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (cauchyEigenvalueDensity s N hs x))

instance cauchyEigenvalueMeasure_isProbabilityMeasure (s : ℝ) (N : ℕ) (hs : 0<s) :
    IsProbabilityMeasure (cauchyEigenvalueMeasure s N hs) where
  measure_univ := by
    rw [cauchyEigenvalueMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
        (integrable_cauchyEigenvalueDensity s N hs)
        (Filter.Eventually.of_forall (cauchyEigenvalueDensity_nonneg s N hs)),
      integral_cauchyEigenvalueDensity]
    exact ENNReal.ofReal_one

theorem cauchyWeylAngularConstant_one : cauchyWeylAngularConstant 1=1 := by
  norm_num [cauchyWeylAngularConstant]

theorem hermitianCauchyDensity_diagonal_one (s : ℝ) (hs : 0<s) (x : Fin 1 → ℝ) :
    hermitianCauchyDensity s 1 hs (hermitianDiagonal x)=cauchyEigenvalueDensity s 1 hs x := by
  rw [hermitianCauchyDensity,printedCauchyMatrixNormalizer_eq_angular_mul_actual s 1 hs,
    cauchyWeylAngularConstant_one,one_mul]
  simp [cauchyEigenvalueDensity,eigenvalueVandermonde,pow_two,
    hermitianDiagonal,cauchyWeight]

theorem continuous_cauchyEigenvalueDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    Continuous (cauchyEigenvalueDensity s N hs) := by
  have hw : Continuous (cauchyWeight (s+(N:ℝ))) := by
    unfold cauchyWeight
    apply Continuous.rpow_const
    · fun_prop
    · intro x
      left
      positivity
  unfold cauchyEigenvalueDensity eigenvalueVandermonde
  apply Continuous.div_const
  apply Continuous.mul
  · fun_prop
  · exact continuous_finsetProd _ (fun i _ => hw.comp (continuous_apply i))

theorem integral_cauchyEigenvalueMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : ℝ) (N : ℕ) (hs : 0<s) (f : (Fin N → ℝ) → E) :
    (∫ x,f x ∂cauchyEigenvalueMeasure s N hs)=
      ∫ x,cauchyEigenvalueDensity s N hs x • f x := by
  unfold cauchyEigenvalueMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_cauchyEigenvalueDensity s N hs).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (cauchyEigenvalueDensity_nonneg s N hs _)]

theorem integrable_cauchyEigenvalueMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : ℝ) (N : ℕ) (hs : 0<s) (f : (Fin N → ℝ) → E) :
    Integrable f (cauchyEigenvalueMeasure s N hs) ↔
      Integrable (fun x => cauchyEigenvalueDensity s N hs x • f x) := by
  unfold cauchyEigenvalueMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_cauchyEigenvalueDensity s N hs).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (cauchyEigenvalueDensity_nonneg s N hs _)]

/-- In size one the real entry identifies the matrix with its actual spectrum. -/
@[expose] def hermitianOneEigenvalueEquiv : HermitianMatrix 1 ≃ᵐ (Fin 1 → ℝ) :=
  hermitianOneRealMeasurableEquiv.trans (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm

theorem hermitianOneEigenvalueEquiv_apply (H : HermitianMatrix 1) :
    hermitianOneEigenvalueEquiv H=H.isHermitian.eigenvalues := by
  have he := H.isHermitian.trace_eq_sum_eigenvalues
  simp only [Matrix.trace,Fin.sum_univ_one] at he
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  exact congrArg Complex.re he

private theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α) (w : α → ℝ≥0∞) (hw : Measurable w) :
    Measure.map e (μ.withDensity w)=(Measure.map e μ).withDensity (fun y => w (e.symm y)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS,
    withDensity_apply _ (e.measurable hS),withDensity_apply _ hS,
    setLIntegral_map (f := fun y => w (e.symm y)) hS
      (hw.comp e.symm.measurable) e.measurable]
  simp only [MeasurableEquiv.symm_apply_apply]

theorem map_hermitianEntryMeasure_one_eigenvalues :
    Measure.map hermitianOneEigenvalueEquiv (hermitianEntryMeasure 1)=volume := by
  rw [hermitianOneEigenvalueEquiv,MeasurableEquiv.coe_trans,
    ←Measure.map_map (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm.measurable
      hermitianOneRealMeasurableEquiv.measurable,
    map_hermitianEntryMeasure_one_real]
  exact (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm.map_eq

/-- Exact pushforward of the literal matrix law, for size one. -/
theorem map_hermitianCauchyMeasure_one_eigenvalues (s : ℝ) (hs : 0<s) :
    Measure.map hermitianOneEigenvalueEquiv (hermitianCauchyMeasure s 1 hs)=
      cauchyEigenvalueMeasure s 1 hs := by
  rw [hermitianCauchyMeasure,map_withDensity_measurableEquiv _ _ _
    (continuous_hermitianCauchyDensity s 1 hs).measurable.ennreal_ofReal,
    map_hermitianEntryMeasure_one_eigenvalues]
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (hermitianCauchyDensity_diagonal_one s hs x)

/-- The same size-one pushforward stated with Mathlib's actual eigenvalues. -/
theorem map_hermitianCauchyMeasure_one_spectrum (s : ℝ) (hs : 0<s) :
    Measure.map (fun H : HermitianMatrix 1 => H.isHermitian.eigenvalues)
      (hermitianCauchyMeasure s 1 hs)=cauchyEigenvalueMeasure s 1 hs := by
  have he : (fun H : HermitianMatrix 1 => H.isHermitian.eigenvalues)=
      hermitianOneEigenvalueEquiv := funext (fun H => (hermitianOneEigenvalueEquiv_apply H).symm)
  rw [he]
  exact map_hermitianCauchyMeasure_one_eigenvalues s hs

instance hermitianCauchyMeasure_one_isProbabilityMeasure (s : ℝ) (hs : 0<s) :
    IsProbabilityMeasure (hermitianCauchyMeasure s 1 hs) where
  measure_univ := by
    have he := congrArg (fun μ : Measure (Fin 1 → ℝ) => μ Set.univ)
      (map_hermitianCauchyMeasure_one_eigenvalues s hs)
    rw [Measure.map_apply hermitianOneEigenvalueEquiv.measurable MeasurableSet.univ] at he
    simpa only [Set.preimage_univ,measure_univ] using he

/-- Integral transport for arbitrary tests in size one. -/
theorem integral_hermitianCauchyMeasure_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : ℝ) (hs : 0<s) (f : HermitianMatrix 1 → E) :
    (∫ H,f H ∂hermitianCauchyMeasure s 1 hs)=
      ∫ x,f (hermitianDiagonal x) ∂cauchyEigenvalueMeasure s 1 hs := by
  rw [←map_hermitianCauchyMeasure_one_eigenvalues s hs,
    integral_map_equiv hermitianOneEigenvalueEquiv]
  simp only [show ∀ H : HermitianMatrix 1,
    hermitianDiagonal (hermitianOneEigenvalueEquiv H)=H from
      hermitianOneEigenvalueEquiv.symm_apply_apply]

theorem integrable_hermitianCauchyMeasure_one_iff {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (hs : 0<s) (f : HermitianMatrix 1 → E) :
    Integrable f (hermitianCauchyMeasure s 1 hs) ↔
      Integrable (fun x => f (hermitianDiagonal x)) (cauchyEigenvalueMeasure s 1 hs) := by
  rw [←map_hermitianCauchyMeasure_one_eigenvalues s hs,
    integrable_map_equiv hermitianOneEigenvalueEquiv]
  simp only [Function.comp_def,show ∀ H : HermitianMatrix 1,
    hermitianDiagonal (hermitianOneEigenvalueEquiv H)=H from
      hermitianOneEigenvalueEquiv.symm_apply_apply]

private theorem trace_hermitianMomentObservable_diagonal_one (x : Fin 1 → ℝ) (k : ℂ) :
    Matrix.trace (hermitianMomentObservable (hermitianDiagonal x : Matrix (Fin 1) (Fin 1) ℂ) (hermitianDiagonal x).isHermitian k)=
      ∑ a : Fin 1, (((|x a|:ℝ):ℂ)^(2*k+2)+((|x a|:ℝ):ℂ)^(2*k)) := by
  rw [trace_hermitianMomentObservable,←hermitianOneEigenvalueEquiv_apply]
  rfl

/-- The actual matrix trace expectation equals the eigenvalue moment in size
one, on the source convergence strip. No general-size bridge is assumed. -/
theorem integral_hermitianMomentObservable_one_eq_eigenvalueMoment (s : ℝ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ H : HermitianMatrix 1,Matrix.trace (hermitianMomentObservable (H : Matrix (Fin 1) (Fin 1) ℂ) H.isHermitian k)
      ∂hermitianCauchyMeasure s 1 hs)=cauchyEigenvalueMoment s 1 hs k hk hsk := by
  rw [integral_hermitianCauchyMeasure_one,integral_cauchyEigenvalueMeasure]
  simp only [trace_hermitianMomentObservable_diagonal_one,Complex.real_smul]
  unfold cauchyEigenvalueMoment
  congr 1
  funext x
  exact mul_comm _ _

theorem integrable_hermitianMomentObservable_one (s : ℝ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (fun H : HermitianMatrix 1 => Matrix.trace (hermitianMomentObservable (H : Matrix (Fin 1) (Fin 1) ℂ) H.isHermitian k))
      (hermitianCauchyMeasure s 1 hs) := by
  rw [integrable_hermitianCauchyMeasure_one_iff,integrable_cauchyEigenvalueMeasure_iff]
  simpa only [trace_hermitianMomentObservable_diagonal_one,Complex.real_smul,mul_comm] using
    integrable_cauchyEigenvalueMoment s 1 hs k hk hsk

end CauchyMoments
end
