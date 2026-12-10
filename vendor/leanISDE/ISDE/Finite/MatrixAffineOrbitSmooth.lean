import ISDE.Finite.MatrixAffineOrbitMoments
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiating the actual affine Hermitian orbit in its initial state.
The ambient smooth orbit restricts to the positive-cone transition action. -/

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open MatrixBougerol.AffineExpectationDerivatives
open MatrixBougerol.HermitianAffineExpectation (conjugation continuous_conjugation
  conjugation_coe norm_conjugation_le)

variable {N : ℕ}

noncomputable local instance endoNormedGroup (N : ℕ) :
    NormedAddCommGroup (Hermitian N →L[ℝ] Hermitian N) := inferInstance

noncomputable local instance dualNormedGroup (N : ℕ) : NormedAddCommGroup (Hermitian N →L[ℝ] ℝ) :=
  inferInstance

/-- The extension of the positive affine kernel action to all ambient
Hermitian initial matrices, with exactly the same parameter law. -/
noncomputable def matrixAffineAmbientOrbit (μ : Measure (PositiveMatrixAffineParameters N))
    (f : Hermitian N → ℝ) (H : Hermitian N) : ℝ :=
  ∫ q, f (conjugation N q.1 (H + q.2.val)) ∂μ

private noncomputable def affineLinear (q : PositiveMatrixAffineParameters N) :
    Hermitian N →L[ℝ] Hermitian N := conjugation N q.1

private noncomputable def affineTranslation (q : PositiveMatrixAffineParameters N) : Hermitian N :=
  affineLinear q q.2.val

private theorem continuous_affineLinear : Continuous (@affineLinear N) :=
  (continuous_conjugation N).comp continuous_fst

private theorem continuous_affineTranslation : Continuous (@affineTranslation N) :=
  continuous_affineLinear.clm_apply (continuous_subtype_val.comp continuous_snd)

private theorem matrixAffineAmbientOrbit_eq_integral_linear_add_translation
    (μ : Measure (PositiveMatrixAffineParameters N)) (f : Hermitian N → ℝ) :
    matrixAffineAmbientOrbit μ f = fun H => ∫ q, f (affineLinear q H + affineTranslation q) ∂μ := by
  funext H
  simp only [matrixAffineAmbientOrbit, affineLinear, affineTranslation, map_add]

/-- On the positive cone both the argument and the law of the ambient orbit
are those of the original affine transition. -/
theorem matrixAffineAmbientOrbit_eq_integral_kernel (μ : Measure (PositiveMatrixAffineParameters N))
    [IsFiniteMeasure μ] (f : Hermitian N → ℝ) (hf : Continuous f) (H : PositiveHermitian N) :
    matrixAffineAmbientOrbit μ f H.val =
      ∫ X, f X.val ∂(positiveMatrixAffineKernel μ H) := by
  rw [positiveMatrixAffineKernel_apply]
  have hg : Continuous (fun X : PositiveHermitian N => f X.val) := hf.comp continuous_subtype_val
  have h_eval : Continuous (fun q : PositiveMatrixAffineParameters N => matrixAffineEvaluate (H,q)) :=
    continuous_matrixAffineEvaluate.comp (continuous_const.prodMk continuous_id)
  rw [integral_map h_eval.measurable.aemeasurable hg.measurable.aestronglyMeasurable]
  rfl

private theorem integrable_norm_affineLinear
    (μ : Measure (PositiveMatrixAffineParameters N))
    (h₂ : Integrable (fun q => ‖q.1‖ ^ 2) μ) :
    Integrable (fun q => ‖affineLinear q‖) μ := by
  have hmeas : AEStronglyMeasurable (fun q => ‖affineLinear q‖) μ :=
    continuous_affineLinear.norm.stronglyMeasurable.aestronglyMeasurable
  apply h₂.mono' hmeas
  exact Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_conjugation_le N q.1

private theorem integrable_norm_sq_affineLinear
    (μ : Measure (PositiveMatrixAffineParameters N))
    (h₄ : Integrable (fun q => ‖q.1‖ ^ 4) μ) :
    Integrable (fun q => ‖affineLinear q‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun q => ‖affineLinear q‖ ^ 2) μ :=
    (continuous_affineLinear.norm.pow 2).stronglyMeasurable.aestronglyMeasurable
  apply h₄.mono' hmeas
  exact Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_conjugation_le N q.1) 2
    simpa [affineLinear, ← pow_mul] using h

/-- The actual orbit has two continuous Fréchet derivatives once the second
and fourth moments of its sampled matrix multiplier are finite. -/
theorem contDiff_two_matrixAffineAmbientOrbit
    (μ : Measure (PositiveMatrixAffineParameters N)) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun q => ‖q.1‖ ^ 2) μ)
    (h₄ : Integrable (fun q => ‖q.1‖ ^ 4) μ)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (matrixAffineAmbientOrbit μ f) := by
  rw [matrixAffineAmbientOrbit_eq_integral_linear_add_translation]
  exact expectation_contDiff_two affineLinear affineTranslation
    continuous_affineLinear.stronglyMeasurable continuous_affineTranslation.stronglyMeasurable
    (integrable_norm_affineLinear μ h₂) (integrable_norm_sq_affineLinear μ h₄) f hf hc

/-- First derivative of the actual affine action under the parameter
integral. The conjugation operates on the direction as well as on the state. -/
theorem hasFDerivAt_matrixAffineAmbientOrbit
    (μ : Measure (PositiveMatrixAffineParameters N)) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun q => ‖q.1‖ ^ 2) μ)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (H : Hermitian N) :
    HasFDerivAt (matrixAffineAmbientOrbit μ f)
      (∫ q, (fderiv ℝ f (conjugation N q.1 (H + q.2.val))).comp (conjugation N q.1) ∂μ) H := by
  rw [matrixAffineAmbientOrbit_eq_integral_linear_add_translation]
  simpa only [first, affineLinear, affineTranslation, map_add] using
    hasFDerivAt_expectation affineLinear affineTranslation continuous_affineLinear.stronglyMeasurable
      continuous_affineTranslation.stronglyMeasurable (integrable_norm_affineLinear μ h₂) f hf hc H

/-- The orbit derivative in a chosen Hermitian direction is the integral
of the corresponding pushed-forward direction. -/
theorem fderiv_matrixAffineAmbientOrbit_apply
    (μ : Measure (PositiveMatrixAffineParameters N)) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun q => ‖q.1‖ ^ 2) μ)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (H V : Hermitian N) :
    fderiv ℝ (matrixAffineAmbientOrbit μ f) H V =
      ∫ q, fderiv ℝ f (conjugation N q.1 (H + q.2.val)) (conjugation N q.1 V) ∂μ := by
  rw [(hasFDerivAt_matrixAffineAmbientOrbit μ h₂ f hf hc H).fderiv]
  obtain ⟨_, B, _, _, _, _, _, hB, _⟩ := compact_bounds f hf hc
  have hmeas : AEStronglyMeasurable (fun q => first f (affineLinear q) (affineTranslation q) H) μ :=
    (stronglyMeasurable_first affineLinear affineTranslation continuous_affineLinear.stronglyMeasurable
      continuous_affineTranslation.stronglyMeasurable f hf H).aestronglyMeasurable
  have hi : Integrable (fun q => first f (affineLinear q) (affineTranslation q) H) μ :=
    ((integrable_norm_affineLinear μ h₂).const_mul B).mono' hmeas
      (Eventually.of_forall fun q =>
        (norm_first_le f _ _ _).trans
          (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg (affineLinear q))))
  simpa only [first, affineLinear, affineTranslation, ← map_add, ContinuousLinearMap.comp_apply]
    using (ContinuousLinearMap.integral_apply hi V)

private theorem continuous_affineDerivativeEnvelope (f : Hermitian N → ℝ)
    (hf : ContDiff ℝ 2 f) : Continuous (fun Y => ‖fderiv ℝ f Y‖ * ‖Y‖) :=
  (hf.continuous_fderiv (by norm_num)).norm.mul continuous_norm

private theorem hasCompactSupport_affineDerivativeEnvelope (f : Hermitian N → ℝ)
    (hc : HasCompactSupport f) : HasCompactSupport (fun Y => ‖fderiv ℝ f Y‖ * ‖Y‖) :=
  (hc.fderiv ℝ).norm.mul_right

/-- A compactly supported continuous ambient function restricts to a
function vanishing at infinity on the closed positive cone. -/
noncomputable def matrixAmbientTestRestrictionC0 (f : Hermitian N → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) : C₀(PositiveHermitian N, ℝ) where
  toFun H := f H.val
  continuous_toFun := hf.comp continuous_subtype_val
  zero_at_infty' := hc.is_zero_at_infty.comp
    (isProperMap_iff_tendsto_cocompact.mp isClosed_positiveHermitian.isProperMap_subtypeVal).2

/-- The derivative envelope on the positive cone. Its Feller orbit controls
all derivative directions between zero and the initial matrix. -/
noncomputable def matrixAffineDerivativeEnvelopeC0 (f : Hermitian N → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : C₀(PositiveHermitian N, ℝ) :=
  matrixAmbientTestRestrictionC0 (fun Y => ‖fderiv ℝ f Y‖ * ‖Y‖)
    (continuous_affineDerivativeEnvelope f hf) (hasCompactSupport_affineDerivativeEnvelope f hc)

private theorem norm_conjugation_le_of_direction
    (q : PositiveMatrixAffineParameters N) (H : PositiveHermitian N) (V : Hermitian N)
    (hV : (V : ComplexMatrix N).PosSemidef)
    (hHV : ((H.val - V : Hermitian N) : ComplexMatrix N).PosSemidef) :
    ‖conjugation N q.1 V‖ ≤ ‖conjugation N q.1 (H.val + q.2.val)‖ := by
  change ‖(conjugation N q.1 V : ComplexMatrix N)‖ ≤
    ‖(conjugation N q.1 (H.val + q.2.val) : ComplexMatrix N)‖
  apply CStarAlgebra.norm_le_norm_of_le_of_nonneg
  · apply Matrix.le_iff.mpr
    change (((conjugation N q.1 (H.val + q.2.val) -
      conjugation N q.1 V) : Hermitian N) : ComplexMatrix N).PosSemidef
    rw [← map_sub, conjugation_coe]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [add_sub_right_comm]
    exact hHV.add q.2.property
  · rw [conjugation_coe]
    exact (hV.mul_mul_conjTranspose_same q.1).nonneg

/-- Any positive direction dominated by the initial matrix pushes forward
to a direction dominated by the output matrix. Consequently the derivative
along that direction is bounded by the original kernel action on a fixed
compactly supported derivative envelope. -/
theorem norm_fderiv_matrixAffineAmbientOrbit_apply_le
    (μ : Measure (PositiveMatrixAffineParameters N)) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun q => ‖q.1‖ ^ 2) μ)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (H : PositiveHermitian N) (V : Hermitian N) (hV : (V : ComplexMatrix N).PosSemidef)
    (hHV : ((H.val - V : Hermitian N) : ComplexMatrix N).PosSemidef) :
    ‖fderiv ℝ (matrixAffineAmbientOrbit μ f) H.val V‖ ≤
      ∫ Y, matrixAffineDerivativeEnvelopeC0 f hf hc Y ∂(positiveMatrixAffineKernel μ H) := by
  let g (Y : Hermitian N) := ‖fderiv ℝ f Y‖ * ‖Y‖
  have hg : Continuous g := continuous_affineDerivativeEnvelope f hf
  change ‖fderiv ℝ (matrixAffineAmbientOrbit μ f) H.val V‖ ≤
    ∫ Y : PositiveHermitian N, g Y.val ∂(positiveMatrixAffineKernel μ H)
  rw [← matrixAffineAmbientOrbit_eq_integral_kernel μ g hg,
    fderiv_matrixAffineAmbientOrbit_apply μ h₂ f hf hc, matrixAffineAmbientOrbit]
  apply (norm_integral_le_integral_norm _).trans
  have hq : Continuous (fun q : PositiveMatrixAffineParameters N =>
      conjugation N q.1 (H.val + q.2.val)) :=
    continuous_affineLinear.clm_apply
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support
    (hasCompactSupport_affineDerivativeEnvelope f hc)
  have hi : Integrable (fun q => g (conjugation N q.1 (H.val + q.2.val))) μ :=
    (integrable_const C).mono' (hg.comp hq).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun q => hC _)
  apply integral_mono_of_nonneg (Eventually.of_forall fun q => norm_nonneg _) hi
  exact Eventually.of_forall fun q => by
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_conjugation_le_of_direction q H V hV hHV) (norm_nonneg _))

open LaguerreGeneral.Internal (faithfulBrownianMeasure)

/-- The parameter law entering the actual matrix semigroup, with the same
multiplicative solution and normalization as its transition kernel. -/
noncomputable def matrixCanonicalAffineLaw (η : ℝ) (N : ℕ) (t : ℝ≥0) :
    Measure (PositiveMatrixAffineParameters N) :=
  (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))).map
    ((matrixCanonicalMultiplicative η N).affineParameters t)

instance isProbabilityMeasure_matrixCanonicalAffineLaw (η : ℝ) (N : ℕ) (t : ℝ≥0) :
    IsProbabilityMeasure (matrixCanonicalAffineLaw η N t) :=
  (Measure.isProbabilityMeasure_map_iff
    ((matrixCanonicalMultiplicative η N).measurable_affineParameters t).aemeasurable).mpr inferInstance

theorem integrable_matrixCanonicalAffineLaw_norm_pow (η : ℝ) (N : ℕ) (t : ℝ≥0) (k : ℕ) :
    Integrable (fun q => ‖q.1‖ ^ (2^(k+1))) (matrixCanonicalAffineLaw η N t) :=
  (matrixCanonicalMultiplicative η N).integrable_affineParameters_norm_pow k t

/-- The ambient extension of the fixed-time orbit of the constructed matrix
semigroup. -/
noncomputable def matrixCanonicalAffineAmbientOrbit (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) : Hermitian N → ℝ :=
  matrixAffineAmbientOrbit (matrixCanonicalAffineLaw η N t) f

theorem contDiff_two_matrixCanonicalAffineAmbientOrbit (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (matrixCanonicalAffineAmbientOrbit η t f) :=
  contDiff_two_matrixAffineAmbientOrbit _ (integrable_matrixCanonicalAffineLaw_norm_pow η N t 0)
    (integrable_matrixCanonicalAffineLaw_norm_pow η N t 1) f hf hc

theorem fderiv_matrixCanonicalAffineAmbientOrbit_apply (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (H V : Hermitian N) :
    fderiv ℝ (matrixCanonicalAffineAmbientOrbit η t f) H V =
      ∫ q, fderiv ℝ f (conjugation N q.1 (H + q.2.val)) (conjugation N q.1 V)
        ∂(matrixCanonicalAffineLaw η N t) :=
  fderiv_matrixAffineAmbientOrbit_apply _ (integrable_matrixCanonicalAffineLaw_norm_pow η N t 0)
    f hf hc H V

theorem matrixCanonicalAffineAmbientOrbit_eq_operator (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (H : PositiveHermitian N) :
    matrixCanonicalAffineAmbientOrbit η t f H.val =
      (isFeller_matrixMarkovSemigroup η N).operator t (matrixAmbientTestRestrictionC0 f hf hc) H := by
  rw [IsFeller.operator_apply]
  exact matrixAffineAmbientOrbit_eq_integral_kernel (matrixCanonicalAffineLaw η N t) f hf H

/-- The actual Feller orbit of a single fixed test controls the directional
derivative for every positive direction dominated by the initial state. -/
theorem norm_fderiv_matrixCanonicalAffineAmbientOrbit_apply_le (η : ℝ) (t : ℝ≥0)
    (h₂ : Integrable (fun q => ‖q.1‖ ^ 2) (matrixCanonicalAffineLaw η N t))
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (H : PositiveHermitian N) (V : Hermitian N) (hV : (V : ComplexMatrix N).PosSemidef)
    (hHV : ((H.val - V : Hermitian N) : ComplexMatrix N).PosSemidef) :
    ‖fderiv ℝ (matrixCanonicalAffineAmbientOrbit η t f) H.val V‖ ≤
      (isFeller_matrixMarkovSemigroup η N).operator t (matrixAffineDerivativeEnvelopeC0 f hf hc) H := by
  rw [IsFeller.operator_apply]
  exact norm_fderiv_matrixAffineAmbientOrbit_apply_le (matrixCanonicalAffineLaw η N t)
    h₂ f hf hc H V hV hHV

end ISDE.Finite
