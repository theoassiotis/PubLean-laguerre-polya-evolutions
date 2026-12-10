import ISDE.Intertwiners.HaarCornerDiagonals
import ISDE.Intertwiners.PositivePureMatrixDiagonal
import ISDE.Intertwiners.PositivePureMatrixInvariance
import OrbitalBeta.Boundary.ConditionalArrayLaw

/-! Identification of the actual positive coherent boundary with the Gaussian
rank-one matrix of (42)–(43) in arXiv:2408.00717v2. Finite invariant matrix
laws are determined by their joint diagonals. The Haar corner factorisation
identifies the pure orbital law's entire diagonal vector. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace ISDE

open OV.MatrixModel OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations OrbitalBetaRandomEntire
open Approximation
open OrbitalBetaRandomEntire.FiniteMatrix

/-- At every positive finite size the explicit model is the normalized
Haar spectral mixture over the actual pure boundary row. -/
theorem positivePureFiniteMatrixLaw_eq_haarSpectralMixture (n : ℕ) (w : OmegaPlus) :
    positivePureFiniteMatrixLaw (n+1) w =
      haarSpectralMixture n (boundaryDACorner n (orbitalPositive w)) := by
  apply invariant_eq_of_realDiagonal_law_eq _ _ (positivePureFiniteMatrixLaw_invariant _ w)
    (haarSpectralMixture_invariant _ _)
  rw [positivePureFiniteMatrixLaw_map_diagonal, haarSpectralMixture_boundary_map_diagonal]

theorem positivePureFiniteMatrixLaw_map_spectrum (n : ℕ) (w : OmegaPlus) :
    (positivePureFiniteMatrixLaw (n+1) w).map (fun A => ofTuple (eigenvalues A)) =
      boundaryDACorner n (orbitalPositive w) := by
  rw [positivePureFiniteMatrixLaw_eq_haarSpectralMixture, haarSpectralMixture_map_spectrum]

/-- The clipped spectral map is globally defined. Clipping is inactive
almost surely on the concrete positive rank-one law. -/
noncomputable def positiveMatrixSpectrum {N : ℕ} (A : Hermitian N) : WFin N :=
  ⟨fun i => max 0 (eigenvalues A).x i,
    fun _ _ hij => max_le_max_left _ ((eigenvalues A).ordered hij), fun _ => le_max_left _ _⟩

theorem measurable_positiveMatrixSpectrum (N : ℕ) : Measurable (@positiveMatrixSpectrum N) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  exact measurable_const.max ((OV.Tuple.continuous_entry i).measurable.comp (measurable_eigenvalues N))

theorem orbitalRow_positiveMatrixSpectrum_of_posSemidef {N : ℕ} (A : Hermitian N)
    (hA : A.val.PosSemidef) :
    orbitalRow (positiveMatrixSpectrum A) = ofTuple (eigenvalues A) := by
  apply Subtype.ext
  funext i
  apply max_eq_right
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have he := (A.property.posSemidef_iff_eigenvalues_nonneg.mp hA)
    (e (Fin.cast (Fintype.card_fin N).symm i))
  simpa only [Matrix.IsHermitian.eigenvalues, Pi.zero_apply, Equiv.symm_apply_apply,
    OV.MatrixModel.eigenvalues, e] using he

theorem ae_positivePureFiniteMatrixLaw_posSemidef (N : ℕ) (w : OmegaPlus) :
    ∀ᵐ A ∂positivePureFiniteMatrixLaw N w, A.val.PosSemidef := by
  rw [positivePureFiniteMatrixLaw]
  exact (ae_map_iff (measurable_positivePureFiniteMatrix N w).aemeasurable
    (Matrix.posSemidef_is_closed.measurableSet.preimage measurable_subtype_coe)).mpr
      (ae_positivePureFinite_posSemidef N w)

theorem positivePureFiniteMatrixLaw_map_positiveSpectrum (n : ℕ) (w : OmegaPlus) :
    (positivePureFiniteMatrixLaw (n+1) w).map positiveMatrixSpectrum = positiveBoundaryLink n w := by
  apply (measurableEmbedding_orbitalRow (n+1)).map_injective
  rw [Measure.map_map continuous_orbitalRow.measurable (measurable_positiveMatrixSpectrum (n+1)),
    map_positiveBoundaryLink, ← positivePureFiniteMatrixLaw_map_spectrum]
  apply Measure.map_congr
  filter_upwards [ae_positivePureFiniteMatrixLaw_posSemidef (n+1) w] with A hA
  exact orbitalRow_positiveMatrixSpectrum_of_posSemidef A hA

/-- Equation (43) on the precise positive chamber. Dimension (n+1)
corresponds to the source's corner index (n+1), since Lean starts at zero. -/
theorem positivePureMatrixLaw_map_corner_positiveSpectrum (n : ℕ) (w : OmegaPlus) :
    (positivePureMatrixLaw w).map (fun A => positiveMatrixSpectrum (corner (n+1) A)) =
      positiveBoundaryLink n w := by
  change (positivePureMatrixLaw w).map (positiveMatrixSpectrum ∘ corner (n+1)) = _
  rw [← Measure.map_map (measurable_positiveMatrixSpectrum (n+1)) (measurable_corner (n+1)),
    positivePureMatrixLaw_map_corner, positivePureFiniteMatrixLaw_map_positiveSpectrum]


/-- The entire actual array of principal spectra of an infinite matrix. -/
noncomputable def positiveModelCornerArray (A : InfiniteHermitian) : Draft.Array :=
  fun n => ofTuple (eigenvalues (corner (n+1) A))

theorem measurable_positiveModelCornerArray : Measurable positiveModelCornerArray :=
  Measurable.of_eval fun n =>
    (measurable_ofTuple (n+1)).comp ((measurable_eigenvalues (n+1)).comp (measurable_corner (n+1)))

private theorem arrayPrefix_positiveModelCornerArray (n : ℕ) (A : InfiniteHermitian) :
    arrayPrefix n (positiveModelCornerArray A) = matrixSpectralPrefix n (corner (n+1) A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · rw [arrayPrefix_lower, matrixSpectralPrefix_lower, restrict_corner, ih]
    · rw [arrayPrefix_top, matrixSpectralPrefix_top]
      rfl

theorem positivePureMatrixLaw_map_cornerArray_prefix (n : ℕ) (w : OmegaPlus) :
    ((positivePureMatrixLaw w).map positiveModelCornerArray).map (arrayPrefix n) =
      orbitalBetaPrefixMeasure (.finite thetaOne) n (boundaryDACorner n (orbitalPositive w)) := by
  rw [Measure.map_map (measurable_arrayPrefix n) measurable_positiveModelCornerArray]
  have he : arrayPrefix n ∘ positiveModelCornerArray =
      matrixSpectralPrefix n ∘ corner (n+1) :=
    funext (arrayPrefix_positiveModelCornerArray n)
  rw [he, ← Measure.map_map (measurable_matrixSpectralPrefix n) (measurable_corner _),
    positivePureMatrixLaw_map_corner, positivePureFiniteMatrixLaw_eq_haarSpectralMixture,
    haarSpectralMixture_map_prefix]

private theorem positivePureMatrixLaw_map_cornerArray_row (n : ℕ) (w : OmegaPlus) :
    ((positivePureMatrixLaw w).map positiveModelCornerArray).map (fun a => a n) =
      boundaryDACorner n (orbitalPositive w) := by
  rw [Measure.map_map (measurable_pi_apply n) measurable_positiveModelCornerArray]
  change (positivePureMatrixLaw w).map ((fun (A : Hermitian (n+1)) =>
    ofTuple (eigenvalues A)) ∘ corner (n+1)) = _
  have hR : Measurable (fun A : Hermitian (n+1) => ofTuple (eigenvalues A)) :=
    (measurable_ofTuple (n+1)).comp (measurable_eigenvalues (n+1))
  rw [← Measure.map_map hR (measurable_corner (n+1)), positivePureMatrixLaw_map_corner,
    positivePureFiniteMatrixLaw_map_spectrum]

/-- The actual infinite matrix gives exactly the coherent pure law of the
entire interlacing array, including the joint dependence of all corners. -/
theorem positivePureMatrixLaw_map_cornerArray (w : OmegaPlus) :
    (positivePureMatrixLaw w).map positiveModelCornerArray =
      (unitaryOrbitalBoundary.pure (orbitalPositive w) : Measure Draft.Array) := by
  let P : Draft.Law := ⟨(positivePureMatrixLaw w).map positiveModelCornerArray,
    (Measure.isProbabilityMeasure_map_iff measurable_positiveModelCornerArray.aemeasurable).2
      inferInstance⟩
  have hP : Coherent (dixonAnderson (.finite thetaOne)) P := by
    apply coherent_of_finiteOrbital_prefix
    intro n
    change ((positivePureMatrixLaw w).map positiveModelCornerArray).map (arrayPrefix n) =
      finiteOrbital (dixonAnderson (.finite thetaOne)) n ∘ₘ
        ((positivePureMatrixLaw w).map positiveModelCornerArray).map (fun a => a n)
    rw [positivePureMatrixLaw_map_cornerArray_row, positivePureMatrixLaw_map_cornerArray_prefix]
    rfl
  have he : P = unitaryOrbitalBoundary.pure (orbitalPositive w) := by
    refine coherent_law_ext (.finite thetaOne) _ _ hP
      (unitaryOrbitalBoundary.classification.1 (orbitalPositive w)).1 fun n => ?_
    rw [← boundaryDACorner_apply]
    exact positivePureMatrixLaw_map_cornerArray_row n w
  exact congrArg (fun law : Draft.Law => (law : Measure Draft.Array)) he

end ISDE
