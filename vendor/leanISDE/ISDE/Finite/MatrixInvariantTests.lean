import ISDE.Finite.MatrixAffineOrbitSmooth
import ISDE.Finite.MatrixAffineParameterLaw
import ISDE.Finite.PhysicalSymmetricGenerator
import ISDE.Approximation.C0Tests
import ISDE.Approximation.PositiveUniformApprox
import Mathlib.MeasureTheory.Group.Integral

/-! Compactly supported invariant Hermitian tests are dense on the
positive chamber after restriction to the diagonal. -/

open Filter Matrix MeasureTheory Set
open scoped ContDiff Matrix.Norms.L2Operator Topology ZeroAtInfty

namespace ISDE.Finite

open Approximation CauchyMoments
open OrbitalBeta.Foundations OrbitalBeta.Draft OV.MatrixModel
open MatrixBougerol.HermitianAffineExpectation (conjugation continuous_conjugation conjugation_coe)

variable {N : ℕ}

/-- The real diagonal section on the entire row space as a continuous linear map. -/
noncomputable def hermitianDiagonalCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] Hermitian N :=
  ({ toFun := hermitianDiagonal
     map_add' := fun x y => by
       apply Subtype.ext
       change Matrix.diagonal (fun i => ((x i + y i : ℝ) : ℂ)) =
         Matrix.diagonal (fun i => (x i : ℂ)) + Matrix.diagonal (fun i => (y i : ℂ))
       simp only [Complex.ofReal_add, ← Matrix.diagonal_add]
     map_smul' := fun r x => by
       apply Subtype.ext
       change Matrix.diagonal (fun i => ((r * x i : ℝ) : ℂ)) =
         r • Matrix.diagonal (fun i => (x i : ℂ))
       rw [← Matrix.diagonal_smul]
       congr 1
       funext i
       simp only [Complex.ofReal_mul, Pi.smul_apply, Complex.real_smul] } :
    (Fin N → ℝ) →ₗ[ℝ] Hermitian N).toContinuousLinearMap

@[simp] theorem hermitianDiagonalCLM_apply (x : Fin N → ℝ) :
    hermitianDiagonalCLM N x = hermitianDiagonal x := rfl

theorem norm_hermitianDiagonal (x : Fin N → ℝ) : ‖(hermitianDiagonal x : Hermitian N)‖ = ‖x‖ := by
  change ‖(Matrix.diagonal (fun i => (x i : ℂ)) : ComplexMatrix N)‖ = ‖x‖
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (Complex.norm_real (x i)).trans_le (norm_le_pi_norm x i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (Complex.norm_real (x i)).symm.trans_le (norm_le_pi_norm (fun j => (x j : ℂ)) i)

theorem isProperMap_hermitianDiagonal : IsProperMap (@hermitianDiagonal N) := by
  have h : Isometry (hermitianDiagonalCLM N) := AddMonoidHomClass.isometry_of_norm _ norm_hermitianDiagonal
  exact h.isClosedEmbedding.isProperMap

theorem hasCompactSupport_comp_hermitianDiagonal {f : Hermitian N → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (f ∘ hermitianDiagonal) := by
  apply HasCompactSupport.of_support_subset_isCompact (isProperMap_hermitianDiagonal.isCompact_preimage hf)
  intro z hz
  exact subset_closure hz

private noncomputable def absoluteSpectralRow (N : ℕ) (H : Hermitian N) : WFin N :=
  absoluteSortedRow ⟨orderedHermitianEigenvalues H, antitone_orderedHermitianEigenvalues H⟩

private theorem isProperMap_absoluteSpectralRow : IsProperMap (absoluteSpectralRow N) := by
  let eigenvalueRow (H : Hermitian N) : Row N :=
    ⟨orderedHermitianEigenvalues H, antitone_orderedHermitianEigenvalues H⟩
  have hRow : IsProperMap eigenvalueRow := by
    refine isProperMap_iff_isCompact_preimage.mpr
      ⟨continuous_orderedHermitianEigenvalues.subtype_mk _, fun K hK => ?_⟩
    have h := isProperMap_orderedHermitianEigenvalues.isCompact_preimage
      (hK.image continuous_subtype_val)
    convert h using 1
    ext H
    change eigenvalueRow H ∈ K ↔ (eigenvalueRow H).val ∈ Subtype.val '' K
    exact ⟨fun hH => mem_image_of_mem _ hH, fun ⟨x, hx, he⟩ => Subtype.val_injective he ▸ hx⟩
  exact (isProperMap_absoluteSortedRow N).comp hRow

private theorem absoluteSpectralRow_conjugate (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) : absoluteSpectralRow N (hermitianConjugate U H) = absoluteSpectralRow N H := by
  apply congrArg absoluteSortedRow
  exact Subtype.ext (orderedHermitianEigenvalues_conjugate U H)

private theorem absoluteSpectralRow_diagonal (x : WFin N) :
    absoluteSpectralRow N (hermitianDiagonal x.val) = x := by
  unfold absoluteSpectralRow
  rw [show (⟨orderedHermitianEigenvalues (hermitianDiagonal x.val),
    antitone_orderedHermitianEigenvalues _⟩ : Row N) = orbitalRow x from
      Subtype.ext (orderedHermitianEigenvalues_diagonal _ x.property.1)]
  exact absoluteSortedRow_orbitalRow x

private def haarAffineParameters (U : UnitaryMatrix N) : PositiveMatrixAffineParameters N :=
  ((U : ComplexMatrix N), zeroPositiveHermitian N)

private theorem continuous_haarAffineParameters : Continuous (@haarAffineParameters N) :=
  continuous_subtype_val.prodMk continuous_const

private noncomputable def haarAffineLaw (N : ℕ) : Measure (PositiveMatrixAffineParameters N) :=
  (unitaryHaar N).map haarAffineParameters

private instance : IsProbabilityMeasure (haarAffineLaw N) :=
  (Measure.isProbabilityMeasure_map_iff continuous_haarAffineParameters.measurable.aemeasurable).mpr
    inferInstance

private theorem integrable_haarAffineLaw_pow (k : ℕ) :
    Integrable (fun q : PositiveMatrixAffineParameters N => ‖q.1‖ ^ k) (haarAffineLaw N) := by
  apply (integrable_map_measure ((continuous_norm.comp continuous_fst).pow _).aestronglyMeasurable
    continuous_haarAffineParameters.measurable.aemeasurable).2
  have h : Continuous (fun U : UnitaryMatrix N => ‖(U : ComplexMatrix N)‖ ^ k) :=
    (continuous_norm.comp continuous_subtype_val).pow _
  exact h.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

private theorem conjugation_unitary_eq (U : UnitaryMatrix N) (H : Hermitian N) :
    conjugation N (U : ComplexMatrix N) H = hermitianConjugate U H := by
  apply Subtype.ext
  rw [conjugation_coe, hermitianConjugate_coe, Matrix.star_eq_conjTranspose]

private theorem norm_hermitianConjugate (U : UnitaryMatrix N) (H : Hermitian N) :
    ‖(hermitianConjugate U H : Hermitian N)‖ = ‖H‖ := by
  change ‖(hermitianConjugate U H : ComplexMatrix N)‖ = ‖(H : ComplexMatrix N)‖
  rw [hermitianConjugate_coe, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

private noncomputable def invariantAverage (f : Hermitian N → ℝ) :=
  matrixAffineAmbientOrbit (haarAffineLaw N) f

private theorem invariantAverage_eq_integral {f : Hermitian N → ℝ} (hf : Continuous f)
    (H : Hermitian N) : invariantAverage f H = ∫ U, f (hermitianConjugate U H) ∂unitaryHaar N := by
  unfold invariantAverage matrixAffineAmbientOrbit haarAffineLaw
  rw [integral_map continuous_haarAffineParameters.measurable.aemeasurable]
  · simp only [haarAffineParameters, zeroPositiveHermitian, add_zero,
      conjugation_unitary_eq]
  · exact (hf.comp ((continuous_conjugation N).comp continuous_fst |>.clm_apply
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)))).aestronglyMeasurable

private theorem invariantAverage_conjugate {f : Hermitian N → ℝ} (hf : Continuous f)
    (U : UnitaryMatrix N) (H : Hermitian N) :
    invariantAverage f (hermitianConjugate U H) = invariantAverage f H := by
  rw [invariantAverage_eq_integral hf, invariantAverage_eq_integral hf]
  calc
    _ = ∫ V, f (hermitianConjugate (V * U) H) ∂unitaryHaar N := by
      apply integral_congr_ae
      filter_upwards with V
      congr 1
      apply Subtype.ext
      have hmul : ((V * U : UnitaryMatrix N) : ComplexMatrix N) =
          (V : ComplexMatrix N) * (U : ComplexMatrix N) := rfl
      simp only [hermitianConjugate_coe, hmul, star_mul, Matrix.mul_assoc]
    _ = _ := integral_mul_right_eq_self (fun V => f (hermitianConjugate V H)) U

private theorem hasCompactSupport_invariantAverage {f : Hermitian N → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : HasCompactSupport (invariantAverage f) := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Hermitian N)
  apply (isCompact_closedBall (0 : Hermitian N) R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro H hH
  by_contra! hnot
  apply hH
  rw [invariantAverage_eq_integral hf]
  have hz (U : UnitaryMatrix N) : f (hermitianConjugate U H) = 0 := by
    refine image_eq_zero_of_notMem_tsupport ?_
    intro h
    have hm := hR h
    rw [Metric.mem_closedBall, dist_zero_right, norm_hermitianConjugate] at hm
    exact hnot (by rwa [Metric.mem_closedBall, dist_zero_right])
  simp_rw [hz, integral_zero]

/-- A compact invariant Hermitian function restricts to a C₀ function on
the positive chamber through the diagonal section. -/
noncomputable def invariantDiagonalTestC0 (f : Hermitian N → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : C₀(WFin N, ℝ) :=
  finiteSymmetricTestC0 (f ∘ hermitianDiagonal) (hf.comp continuous_hermitianDiagonal)
    (hasCompactSupport_comp_hermitianDiagonal hc)

@[simp] theorem invariantDiagonalTestC0_apply (f : Hermitian N → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (x : WFin N) :
    invariantDiagonalTestC0 f hf hc x = f (hermitianDiagonal x.val) := rfl

/-- Two derivatives in the Hermitian ambient space suffice for the dense
initial family in the affine graph-core proof. -/
def matrixInvariantDiagonalTests (N : ℕ) : Set C₀(WFin N, ℝ) :=
  {v | ∃ (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f),
    (∀ (U : UnitaryMatrix N) H, f (hermitianConjugate U H) = f H) ∧
      invariantDiagonalTestC0 f hf.continuous hc = v}

/-- A proper conjugacy-invariant map pulls back a C₀ function to a uniform
limit of compact C² invariant Hermitian tests. -/
theorem exists_unitaryInvariant_approx_of_proper_spectrum {E : Type*} [TopologicalSpace E]
    (S : Hermitian N → E) (hS : IsProperMap S)
    (hConj : ∀ (U : UnitaryMatrix N) H, S (hermitianConjugate U H) = S H)
    (v : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Hermitian N → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ (U : UnitaryMatrix N) H, f (hermitianConjugate U H) = f H) ∧
      ∀ H, ‖v (S H) - f H‖ ≤ ε := by
  let F := v.comp ⟨⟨S, hS.continuous⟩,
    CocompactMap.tendsto_of_forall_preimage (fun _ hK => hS.isCompact_preimage hK)⟩
  obtain ⟨f, hf, hc, hclose⟩ := exists_compactSmooth_approx_c0 F hε
  let A := invariantAverage f
  have hA : ContDiff ℝ 2 A := contDiff_two_matrixAffineAmbientOrbit (haarAffineLaw N)
    (integrable_haarAffineLaw_pow 2) (integrable_haarAffineLaw_pow 4) f (hf.of_le (by norm_num)) hc
  have hAc : HasCompactSupport A := hasCompactSupport_invariantAverage hf.continuous hc
  refine ⟨A, hA, hAc, invariantAverage_conjugate hf.continuous, fun H => ?_⟩
  have hg : Continuous (fun U : UnitaryMatrix N => f (hermitianConjugate U H)) := by
    simp_rw [← conjugation_unitary_eq]
    exact hf.continuous.comp (((continuous_conjugation N).comp continuous_subtype_val).clm_apply
      continuous_const)
  have hi := hg.integrable_of_hasCompactSupport (μ := unitaryHaar N)
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  have hconst : (∫ _ : UnitaryMatrix N, v (S H) ∂unitaryHaar N) = v (S H) := by simp
  change ‖v (S H) - invariantAverage f H‖ ≤ ε
  rw [invariantAverage_eq_integral hf.continuous, ← hconst,
    ← integral_sub (integrable_const (v (S H))) hi]
  have hbound : ∀ᵐ U ∂unitaryHaar N, ‖v (S H) - f (hermitianConjugate U H)‖ ≤ ε := by
    filter_upwards with U
    have hh := hclose (hermitianConjugate U H)
    change ‖v (S (hermitianConjugate U H)) - f (hermitianConjugate U H)‖ ≤ _ at hh
    rwa [hConj U H] at hh
  simpa using norm_integral_le_of_norm_le_const hbound

/-- Smooth compact approximation of the absolute-spectral pullback and
unitary Haar averaging give dense invariant tests, including all ties. -/
theorem dense_matrixInvariantDiagonalTests (N : ℕ) : Dense (matrixInvariantDiagonalTests N) := by
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨A, hA, hAc, hAI, hclose⟩ := exists_unitaryInvariant_approx_of_proper_spectrum
    (absoluteSpectralRow N) isProperMap_absoluteSpectralRow absoluteSpectralRow_conjugate v (half_pos hε)
  let a := invariantDiagonalTestC0 A hA.continuous hAc
  refine ⟨a, ⟨A, hA, hAc, hAI, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖v x - A (hermitianDiagonal x.val)‖ ≤ ε / 2
  simpa only [absoluteSpectralRow_diagonal x] using hclose (hermitianDiagonal x.val)

end ISDE.Finite
