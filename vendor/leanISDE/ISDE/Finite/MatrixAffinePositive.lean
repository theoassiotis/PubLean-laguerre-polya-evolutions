import ISDE.Finite.MatrixSpectralC0
import ISDE.Finite.MatrixAffineRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Positivity of the exact deterministic integral and congruence in the
matrix variation-of-constants formula (87). -/

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal

namespace ISDE.Finite

private noncomputable def quadraticCLM {N : ℕ} (v : Fin N → ℂ) :
    ComplexMatrix N →L[ℝ] ℂ :=
  (show ComplexMatrix N →ₗ[ℝ] ℂ from
    { toFun := fun H => star v ⬝ᵥ (H *ᵥ v)
      map_add' := fun A B => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun a A => by rw [smul_mulVec, dotProduct_smul]; rfl }).toContinuousLinearMap

/-- The immigration primitive in (87) is positive definite at every positive
time along a continuous path of invertible multiplicative matrices. -/
theorem posDef_integral_mul_conjTranspose {N : ℕ} (M : ℝ≥0 → ComplexMatrix N)
    (hM : Continuous M) (hu : ∀ t, IsUnit (M t)) {T : ℝ≥0} (hT : 0 < T) :
    (∫ r in Ioc (0:ℝ) (T:ℝ), M r.toNNReal * (M r.toNNReal)ᴴ).PosDef := by
  let A (r : ℝ) := M r.toNNReal * (M r.toNNReal)ᴴ
  let J := ∫ r in Ioc (0:ℝ) (T:ℝ), A r
  have hA : Continuous A := (hM.comp continuous_real_toNNReal).mul
    ((hM.comp continuous_real_toNNReal).matrix_conjTranspose)
  have hAi : IntegrableOn A (Ioc 0 (T:ℝ)) := (hA.intervalIntegrable 0 _).1
  have hAp (r : ℝ) : (A r).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self _ ((Matrix.vecMul_injective_iff_isUnit).mpr (hu r.toNNReal))
  have hJH : J.IsHermitian := by
    let L := (starL' ℝ : ComplexMatrix N ≃L[ℝ] ComplexMatrix N).toContinuousLinearMap
    change L J = J
    rw [show L J = ∫ r in Ioc (0:ℝ) (T:ℝ), L (A r) from (L.integral_comp_comm hAi).symm]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => (hAp r).isHermitian
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hJH
  intro v hv
  let q := quadraticCLM v
  let F := Complex.reCLM.comp q
  let G := Complex.imCLM.comp q
  have hp (r : ℝ) : 0 < F (A r) ∧ G (A r) = 0 := by
    have h := Complex.pos_iff.mp ((hAp r).dotProduct_mulVec_pos hv)
    exact ⟨h.1, h.2.symm⟩
  have hre : 0 < F J := by
    rw [show F J = ∫ r in Ioc (0:ℝ) (T:ℝ), F (A r) from (F.integral_comp_comm hAi).symm,
      ← intervalIntegral.integral_of_le T.coe_nonneg]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      ((F.continuous.comp hA).intervalIntegrable 0 _) (fun r => (hp r).1) hT
  have him : G J = 0 := by
    rw [show G J = ∫ r in Ioc (0:ℝ) (T:ℝ), G (A r) from (G.integral_comp_comm hAi).symm]
    simp only [(hp _).2, integral_zero]
  exact Complex.pos_iff.mpr ⟨hre, him.symm⟩

/-- Formula (87) has strictly positive spectrum at positive times, for
every nonnegative initial matrix, including the zero matrix. -/
theorem posDef_matrix_affine_variation {N : ℕ}
    (H : ComplexMatrix N) (hH : H.PosSemidef)
    (M : ℝ≥0 → ComplexMatrix N) (hM : Continuous M) (hu : ∀ t, IsUnit (M t))
    (K : ComplexMatrix N) (hK : IsUnit K) {T : ℝ≥0} (hT : 0 < T) :
    (K * (H + (1 / 2 : ℝ) • (∫ r in Ioc (0:ℝ) (T:ℝ), M r.toNNReal * (M r.toNNReal)ᴴ)) * Kᴴ).PosDef := by
  have hJ := (posDef_integral_mul_conjTranspose M hM hu hT).smul (by norm_num : 0 < (1 / 2 : ℝ))
  exact (Matrix.PosDef.posSemidef_add hH hJ).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hK)

open ProbabilityTheory LaguerreGeneral.Internal

/-- Every actual solution of (74) from a nonnegative matrix is positive
definite at every positive time on one event of full measure. -/
theorem MatrixSDESolution.ae_posDef {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X : MatrixSDESolution D η H₀)
    (hH : (H₀ : ComplexMatrix N).PosSemidef) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → (X.matrix t w : ComplexMatrix N).PosDef := by
  obtain ⟨S⟩ := exists_matrixMultiplicativeSolution D (-1/2) ((η + (N:ℝ))/4)
  filter_upwards [matrixSDESolution_eq_affineRepresentation X S, S.forward_continuous,
    S.inverse_eq_inv] with w hrep hc hunit
  intro t ht
  rw [hrep t]
  exact posDef_matrix_affine_variation H₀.val hH (fun r => S.forward r w) hc
    (fun r => (hunit r).1) ((S.forward t w)⁻¹) (Matrix.isUnit_nonsing_inv_iff.mpr (hunit t).1) ht

/-- The entire matrix path stays in the nonnegative cone, including its
initial point. -/
theorem MatrixSDESolution.ae_posSemidef {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X : MatrixSDESolution D η H₀)
    (hH : (H₀ : ComplexMatrix N).PosSemidef) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, (X.matrix t w : ComplexMatrix N).PosSemidef := by
  filter_upwards [X.ae_posDef hH, X.initial] with w hp hzero
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · change X.X 0 w = matrixCoordinates N H₀ at hzero
    have h : X.matrix 0 w = H₀ := by simp [MatrixSDESolution.matrix, hzero]
    rw [h]
    exact hH
  · exact (hp t ht).posSemidef

end ISDE.Finite
