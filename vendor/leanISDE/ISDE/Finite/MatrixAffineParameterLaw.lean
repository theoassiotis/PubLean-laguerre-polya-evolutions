import ISDE.Finite.MatrixAffineRepresentation
import ISDE.Finite.MatrixAffineKernels
import ISDE.Finite.MatrixAffineRestart
import ISDE.Finite.MatrixMultiplicativeRestart
import MatrixBougerol.PicardLawTransportMaps
import MatrixBougerol.WholePathMeasurability

/-! The actual affine parameters as measurable functions of the forward
multiplicative matrix path. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MatrixMultiplicativeUniqueness (continuous_coordinatesOfMatrix)
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.BrownianFutureIndependence
open MatrixBougerol.WholePathMeasurability

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

def zeroPositiveHermitian (N : ℕ) : PositiveHermitian N :=
  ⟨0, by exact Matrix.PosSemidef.zero⟩

/-- The offset is untouched on the positive cone. The measurable total
map also treats exceptional raw paths of the primitive. -/
noncomputable def matrixToPositiveHermitian (A : ComplexMatrix N) : PositiveHermitian N := by
  classical
  exact if h : A.PosSemidef then ⟨⟨A,h.isHermitian.isSelfAdjoint⟩,h⟩ else zeroPositiveHermitian N

theorem matrixToPositiveHermitian_coe {A : ComplexMatrix N} (h : A.PosSemidef) :
    ((matrixToPositiveHermitian A).val : ComplexMatrix N) = A := by
  simp only [matrixToPositiveHermitian, dif_pos h]

theorem measurable_matrixToPositiveHermitian : Measurable (@matrixToPositiveHermitian N) := by
  classical
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_positiveHermitian (N := N)).measurableSet).measurable_comp_iff.mp
  have hc : IsClosed {A : ComplexMatrix N | IsSelfAdjoint A} :=
    isClosed_eq continuous_star continuous_id
  apply (MeasurableEmbedding.subtype_coe hc.measurableSet).measurable_comp_iff.mp
  have he : (fun A : ComplexMatrix N => ((matrixToPositiveHermitian A).val : ComplexMatrix N)) =
      fun A => if A.PosSemidef then A else 0 := by
    classical
    funext A
    unfold matrixToPositiveHermitian
    by_cases h : A.PosSemidef <;> simp [h, zeroPositiveHermitian]
  change Measurable (fun A : ComplexMatrix N => ((matrixToPositiveHermitian A).val : ComplexMatrix N))
  rw [he]
  have hs : MeasurableSet {A : ComplexMatrix N | A.PosSemidef} :=
    Matrix.posSemidef_is_closed.measurableSet
  exact measurable_id.ite hs measurable_const

private theorem continuous_adjugate : Continuous (fun A : ComplexMatrix N => A.adjugate) := by
  apply continuous_matrix
  intro i j
  simp only [Matrix.adjugate_apply]
  exact (continuous_id.matrix_updateRow _ continuous_const).matrix_det

private theorem measurable_matrix_inv : Measurable (fun A : ComplexMatrix N => A⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_adjugate.measurable

/-- From the multiplicative path alone, recover the inverse endpoint and
the literal half Gram integral used by (87) on continuous unit-valued paths. -/
noncomputable def matrixParametersAt (t : ℝ≥0)
    (p : ℝ≥0 → ComplexMatrix N) : PositiveMatrixAffineParameters N :=
  ((p t)⁻¹, matrixToPositiveHermitian ((1/2:ℝ) • matrixGramPrimitive (fun s q => q s) t p))

theorem measurable_matrixParametersAt (t : ℝ≥0) : Measurable (matrixParametersAt t (N := N)) := by
  apply Measurable.prodMk ((measurable_matrix_inv (N := N)).comp (measurable_pi_apply t))
  apply measurable_matrixToPositiveHermitian.comp
  apply Measurable.const_smul _ (1/2:ℝ)
  apply MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates.measurable.comp
  apply measurable_pi_iff.mpr
  intro k
  let F (p : ℝ≥0 → ComplexMatrix N) (s : ℝ≥0) :=
    coordinatesOfMatrix (p s * (p s)ᴴ) k
  have hF : Measurable F := Measurable.of_eval fun s =>
    (((continuous_apply k).comp continuous_coordinatesOfMatrix).measurable.comp
      ((measurable_pi_apply s).mul (continuous_id.matrix_conjTranspose.measurable.comp
        (measurable_pi_apply s))))
  exact (measurable_pi_apply t).comp
    (MatrixBougerol.PicardLawTransportMaps.measurable_timePrimitive_path.comp hF)

theorem matrixParametersAt_offset_eq_integral (p : ℝ≥0 → ComplexMatrix N)
    (hp : Continuous p) (hu : ∀ s, IsUnit (p s)) (t : ℝ≥0) :
    (((matrixParametersAt t p).2).val : ComplexMatrix N) =
      (1/2:ℝ) • ∫ r in Ioc (0:ℝ) (t:ℝ), p r.toNNReal * (p r.toNNReal)ᴴ := by
  change ((matrixToPositiveHermitian ((1/2:ℝ) • matrixGramPrimitive (fun s q => q s) t p)).val :
    ComplexMatrix N) = _
  rw [matrixGramPrimitive_eq_integral_of_continuous (fun s (q : ℝ≥0 → ComplexMatrix N) => q s) p hp t]
  apply matrixToPositiveHermitian_coe
  rcases eq_zero_or_pos t with rfl | ht
  · simpa using (Matrix.PosSemidef.zero : (0 : ComplexMatrix N).PosSemidef)
  · exact ((posDef_integral_mul_conjTranspose p hp hu ht).smul
      (by norm_num : 0 < (1/2:ℝ))).posSemidef

namespace MatrixMultiplicativeSolution

variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}

/-- The parameters of the affine flow constructed from the actual forward path. -/
noncomputable def affineParameters (S : MatrixMultiplicativeSolution D c ν) (t : ℝ≥0) :
    Ω → PositiveMatrixAffineParameters N :=
  matrixParametersAt t ∘ fun w s => S.forward s w

theorem affineParameters_adapted (S : MatrixMultiplicativeSolution D c ν) :
    ∀ t, Measurable[D.filtration t, inferInstance] (S.affineParameters t) := by
  intro t
  change Measurable[D.filtration t, inferInstance] (fun w => ((S.forward t w)⁻¹,
    matrixToPositiveHermitian ((1/2:ℝ) • matrixGramPrimitive S.forward t w)))
  apply Measurable.prodMk (measurable_matrix_inv.comp (S.forward_adapted t).measurable)
  have hc : Continuous (fun A : ComplexMatrix N => (1/2:ℝ) • A) :=
    continuous_id.const_smul (1/2:ℝ)
  have hm := hc.measurable
  exact measurable_matrixToPositiveHermitian.comp
    (hm.comp (matrixGramPrimitive_adapted _ S.forward S.forward_adapted t).measurable)

theorem measurable_affineParameters (S : MatrixMultiplicativeSolution D c ν) (t : ℝ≥0) :
    Measurable (S.affineParameters t) :=
  (S.affineParameters_adapted t).mono (D.filtration.le t) le_rfl

theorem affineParameters_exact (S : MatrixMultiplicativeSolution D c ν) :
    ∀ᵐ w ∂P, ∀ t,
      (S.affineParameters t w).1 = S.inverse t w ∧
        (((S.affineParameters t w).2).val : ComplexMatrix N) =
          (1/2:ℝ) • ∫ r in Ioc (0:ℝ) (t:ℝ), S.forward r.toNNReal w * (S.forward r.toNNReal w)ᴴ := by
  filter_upwards [S.forward_continuous, S.inverse_eq_inv] with w hw hunit
  intro t
  exact ⟨(hunit t).2.symm, matrixParametersAt_offset_eq_integral _ hw (fun s => (hunit s).1) t⟩

theorem affineParameters_zero (S : MatrixMultiplicativeSolution D c ν) :
    S.affineParameters 0 =ᵐ[P] fun _ => (1, zeroPositiveHermitian N) := by
  filter_upwards [S.affineParameters_exact, S.initial] with w hw h0
  apply Prod.ext
  · exact (hw 0).1.trans (h0 false)
  · apply Subtype.ext
    apply Subtype.ext
    simpa [zeroPositiveHermitian] using (hw 0).2

theorem ae_affineParameters_unit (S : MatrixMultiplicativeSolution D c ν) :
    ∀ᵐ w ∂P, ∀ t, IsUnit (S.affineParameters t w).1 := by
  filter_upwards [S.inverse_eq_inv] with w hunit
  intro t
  exact Matrix.isUnit_nonsing_inv_iff.mpr (hunit t).1

theorem affineParameters_continuous (S : MatrixMultiplicativeSolution D c ν) :
    ∀ᵐ w ∂P, Continuous (fun t => S.affineParameters t w) := by
  filter_upwards [S.affineParameters_exact, S.inverse_continuous,
    matrixGramPrimitive_continuous S.forward S.forward_continuous,
    matrixGramPrimitive_eq_integral S.forward S.forward_continuous] with w hE hK hJ hGram
  apply Continuous.prodMk
  · exact hK.congr fun t => (hE t).1.symm
  · apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    exact (hJ.const_smul (1/2:ℝ)).congr fun t => by
      change (1/2:ℝ) • matrixGramPrimitive S.forward t w = _
      rw [hGram t]
      exact (hE t).2.symm

theorem affineParameters_restart_comp
    {E : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    (S : MatrixMultiplicativeSolution D c ν) (V : MatrixMultiplicativeSolution E c ν) (s t : ℝ≥0)
    (hShift : ∀ᵐ w ∂P, ∀ r, S.forward (s+r) w = S.forward s w * V.forward r w) :
    ∀ᵐ w ∂P, ∀ H : PositiveHermitian N,
      matrixAffineEvaluate (H, S.affineParameters (s+t) w) =
        matrixAffineEvaluate (matrixAffineEvaluate (H,S.affineParameters s w), V.affineParameters t w) := by
  filter_upwards [hShift, S.affineParameters_exact, V.affineParameters_exact,
    S.forward_continuous, V.forward_continuous, S.forward_mul_inverse, V.forward_mul_inverse,
    S.inverse_eq_inv] with w hs hS hV hSc hVc hinvS hinvV hSI
  have hks : S.inverse s w * S.forward s w = 1 := mul_eq_one_comm.mp (hinvS s)
  have hProd :
      S.forward (s+t) w * (V.inverse t w * S.inverse s w) = 1 := by
    rw [hs t, Matrix.mul_assoc, ← Matrix.mul_assoc (V.forward t w), hinvV t, one_mul, hinvS s]
  have hv : S.inverse (s+t) w = V.inverse t w * S.inverse s w :=
    (hSI (s+t)).2.trans (Matrix.inv_eq_right_inv hProd)
  intro H
  apply Subtype.ext
  apply Subtype.ext
  simp only [matrixAffineEvaluate, positiveHermitianAffine_coe, (hS _).1, (hS _).2, (hV _).1, (hV _).2]
  exact matrixAffineVariation_restart (fun r => S.forward r w) (fun r => S.inverse r w)
    (fun r => V.forward r w) (fun r => V.inverse r w) hSc hVc s t hs hks hv H.val.val

end MatrixMultiplicativeSolution

end ISDE.Finite
