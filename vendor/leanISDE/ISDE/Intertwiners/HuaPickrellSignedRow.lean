import MatrixBougerol.HuaPickrellSpectralTransport
import ISDE.Finite.HermitianSimpleSpectrum
import OrbitalBeta.Foundations.RowPolynomial

/-! The existing normalized finite Hua--Pickrell law, adapted to the actual
decreasing signed orbital rows. This file proves static measure transport;
finite dynamics and coherence remain inputs from the companion project.

The measure transport uses the bundled MatrixBougerol modules
`HuaPickrellOrderedMeasure`, `ChamberDensity`, and
`HuaPickrellSpectralTransport`. Reversal introduces no Jacobian factor and
keeps the full complex range Re(s) > -1/2. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations
open MatrixBougerol MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellOrdered

private theorem normalizedWeightMeasure_eq_smul (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) (μ : Measure (Fin N → ℝ)) :
    μ.withDensity (fun x => ENNReal.ofReal (orderedDensity s N hs x)) =
      ENNReal.ofReal ((orderedNormalizer s N hs)⁻¹) •
        μ.withDensity (fun x => ENNReal.ofReal (eigenvalueWeight s N x)) := by
  rw [← withDensity_smul _ ((continuous_eigenvalueWeight s N).measurable.ennreal_ofReal)]
  congr 1
  funext x
  simp only [orderedDensity, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [ENNReal.ofReal_mul (eigenvalueWeight_nonneg s N x), mul_comm]

/-- The same literal normalized eigenvalue density, on the weak decreasing
chamber; the normalizer is unchanged by coordinate reversal. -/
noncomputable def huaPickrellDecreasingMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : Measure (Fin N → ℝ) :=
  (volume.restrict (decreasingChamber N)).withDensity
    (fun x => ENNReal.ofReal (orderedDensity s N hs x))

theorem map_reverse_huaPickrellDecreasingMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (huaPickrellDecreasingMeasure s N hs).map reverseCoordinates = orderedMeasure s N hs := by
  rw [huaPickrellDecreasingMeasure, normalizedWeightMeasure_eq_smul,
    orderedMeasure, normalizedWeightMeasure_eq_smul]
  exact map_scaled_decreasingWeightMeasure s N _

theorem huaPickrellDecreasingMeasure_eq_map_reverse (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    huaPickrellDecreasingMeasure s N hs = (orderedMeasure s N hs).map reverseCoordinates := by
  rw [← map_reverse_huaPickrellDecreasingMeasure s N hs,
    Measure.map_map (measurePreserving_reverseCoordinates N).measurable
      (measurePreserving_reverseCoordinates N).measurable]
  have he : reverseCoordinates ∘ (reverseCoordinates : (Fin N → ℝ) → _) = id :=
    funext (reverseCoordinates_involutive N)
  rw [he, Measure.map_id]

instance huaPickrellDecreasingMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : IsProbabilityMeasure (huaPickrellDecreasingMeasure s N hs) := by
  rw [huaPickrellDecreasingMeasure_eq_map_reverse]
  infer_instance

theorem huaPickrellDecreasingMeasure_ae_antitone (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    ∀ᵐ x ∂huaPickrellDecreasingMeasure s N hs, Antitone x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem (measurableSet_decreasingChamber N)

/-- The normalized law on the receiving project's actual signed row space. -/
noncomputable def huaPickrellSignedRowMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : Measure (Row N) :=
  (huaPickrellDecreasingMeasure s N hs).comap Subtype.val

theorem map_val_huaPickrellSignedRowMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      (volume.restrict {x : Fin N → ℝ | Antitone x}).withDensity
        (fun x => ENNReal.ofReal
          (eigenvalueWeight s N x / orderedNormalizer s N hs)) := by
  change ((huaPickrellDecreasingMeasure s N hs).comap
    (Subtype.val : Row N → Fin N → ℝ)).map Subtype.val = huaPickrellDecreasingMeasure s N hs
  have hm := map_comap_subtype_coe (isClosed_row N).measurableSet
    (huaPickrellDecreasingMeasure s N hs)
  have hr := Measure.restrict_eq_self_of_ae_mem
    (huaPickrellDecreasingMeasure_ae_antitone s N hs)
  exact hm.trans hr

/-- The literal Vandermonde-square density, with the paper's skew parameter
and the existing chamber normalizer. No factorial or scale is added. -/
theorem map_val_huaPickrellSignedRowMeasure_density (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      (volume.restrict {x : Fin N → ℝ | Antitone x}).withDensity
        (fun x => ENNReal.ofReal
          (CauchyMoments.eigenvalueVandermonde x ^ 2 *
            (∏ i, (1 + x i ^ 2) ^ (-s.re - (N : ℝ)) *
              Real.exp (2 * s.im * Real.arctan (x i))) /
            orderedNormalizer s N hs)) :=
  map_val_huaPickrellSignedRowMeasure s N hs

instance huaPickrellSignedRowMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : IsProbabilityMeasure (huaPickrellSignedRowMeasure s N hs) := by
  apply (MeasurableEmbedding.subtype_coe (isClosed_row N).measurableSet).isProbabilityMeasure_comap
  filter_upwards [huaPickrellDecreasingMeasure_ae_antitone s N hs] with a ha
  exact ⟨⟨a,ha⟩,rfl⟩

/-- Coincident coordinates have zero law, although the law is defined on
the full weak chamber and no simple-spectrum premise is imposed. -/
theorem huaPickrellSignedRowMeasure_ae_strictAnti (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    ∀ᵐ a ∂huaPickrellSignedRowMeasure s N hs, StrictAnti a.val := by
  have hinj : ∀ᵐ x ∂huaPickrellDecreasingMeasure s N hs, Function.Injective x := by
    rw [huaPickrellDecreasingMeasure,
      ae_withDensity_iff (measurable_orderedDensity s N hs).ennreal_ofReal]
    apply Filter.Eventually.of_forall
    intro x hx
    by_contra hnot
    apply hx
    simp only [orderedDensity, eigenvalueWeight_zero_of_not_injective s N x hnot,
      zero_div, ENNReal.ofReal_zero]
  have hm : (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      huaPickrellDecreasingMeasure s N hs := map_val_huaPickrellSignedRowMeasure s N hs
  have hmap : ∀ᵐ x ∂(huaPickrellSignedRowMeasure s N hs).map
      (Subtype.val : Row N → Fin N → ℝ), Function.Injective x := by
    rw [hm]
    exact hinj
  have h := ae_of_ae_map (show Measurable (Subtype.val : Row N → Fin N → ℝ) from
    measurable_subtype_coe).aemeasurable hmap
  filter_upwards [h] with a ha
  exact a.property.strictAnti_iff_injective.mpr ha

/-- The finite equilibrium input at the paper's rank `n+1`. -/
noncomputable def huaPickrellSignedRow (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (n : ℕ) :
    ProbabilityMeasure (Row (n+1)) := ⟨huaPickrellSignedRowMeasure s (n+1) hs, inferInstance⟩

/-- The actual decreasing spectrum, retaining every multiplicity. -/
noncomputable def huaPickrellMatrixRow {N : ℕ} (H : CauchyMoments.HermitianMatrix N) : Row N :=
  ⟨Finite.orderedHermitianEigenvalues H, Finite.antitone_orderedHermitianEigenvalues H⟩

theorem continuous_huaPickrellMatrixRow (N : ℕ) : Continuous (@huaPickrellMatrixRow N) :=
  Finite.continuous_orderedHermitianEigenvalues.subtype_mk _

theorem huaPickrellMatrixRow_diagonal {N : ℕ} (x : Row N) :
    huaPickrellMatrixRow (CauchyMoments.hermitianDiagonal x.val) = x :=
  Subtype.ext (Finite.orderedHermitianEigenvalues_diagonal x.val x.property)

private theorem orderedHermitianEigenvalues_increasing_diagonal {N : ℕ}
    (x : Fin N → ℝ) (hx : Monotone x) :
    Finite.orderedHermitianEigenvalues (CauchyMoments.hermitianDiagonal x) =
      reverseCoordinates x := by
  have hc : CauchyMoments.HermitianClassFunction (@Finite.orderedHermitianEigenvalues N) :=
    Finite.orderedHermitianEigenvalues_conjugate
  have hp := hc.diagonal_permutation x Fin.revPerm
  change Finite.orderedHermitianEigenvalues
    (CauchyMoments.hermitianDiagonal (reverseCoordinates x)) = _ at hp
  rw [Finite.orderedHermitianEigenvalues_diagonal _
    ((antitone_reverseCoordinates_iff x).mpr hx)] at hp
  exact hp.symm

/-- The checked matrix law projects to the literal normalized decreasing
row law. This uses the existing class-statistic transport, not dynamics. -/
theorem map_matrixMeasure_huaPickrellMatrixRow (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (MatrixBougerol.HuaPickrellMatrix.matrixMeasure s N hs).map huaPickrellMatrixRow =
      huaPickrellSignedRowMeasure s N hs := by
  have hemb : MeasurableEmbedding (Subtype.val : Row N → Fin N → ℝ) :=
    MeasurableEmbedding.subtype_coe (isClosed_row N).measurableSet
  apply hemb.map_injective
  have hm : ((MatrixBougerol.HuaPickrellMatrix.matrixMeasure s N hs).map
      huaPickrellMatrixRow).map (Subtype.val : Row N → Fin N → ℝ) =
      (MatrixBougerol.HuaPickrellMatrix.matrixMeasure s N hs).map
        Finite.orderedHermitianEigenvalues :=
    Measure.map_map hemb.measurable (continuous_huaPickrellMatrixRow N).measurable
  have ht : (MatrixBougerol.HuaPickrellMatrix.matrixMeasure s N hs).map
      Finite.orderedHermitianEigenvalues = huaPickrellDecreasingMeasure s N hs := by
    rw [MatrixBougerol.HuaPickrellSpectralTransport.map_matrixMeasure_classStatistic_eq_ordered
      s N hs _ Finite.continuous_orderedHermitianEigenvalues.measurable
        Finite.orderedHermitianEigenvalues_conjugate,
      huaPickrellDecreasingMeasure_eq_map_reverse]
    apply Measure.map_congr
    have hsupport : ∀ᵐ x ∂orderedMeasure s N hs, Monotone x := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_increasingChamber N)).mpr
      exact (prob_compl_eq_zero_iff (measurableSet_increasingChamber N)).mp
        (orderedMeasure_compl_increasingChamber s N hs)
    filter_upwards [hsupport] with x hx
    exact orderedHermitianEigenvalues_increasing_diagonal x hx
  exact hm.trans (ht.trans (map_val_huaPickrellSignedRowMeasure s N hs).symm)

end ISDE
