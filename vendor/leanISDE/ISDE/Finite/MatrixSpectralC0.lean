import ISDE.Finite.HermitianSimpleSpectrum
import ISDE.Finite.MatrixUnitaryCovariance
import ISDE.Dynamics
import OV.UnitaryHaar
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The deterministic spectral pullback used in Proposition 3.5 of
arXiv:2408.00717v2. Compactness of the unitary group and the diagonal
section show that ordered eigenvalues form a proper map. -/

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder Topology ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianDiagonal hermitianConjugate hermitianConjugate_coe
  hermitianConjugationContinuousEquiv)

variable {N : ℕ}

theorem continuous_hermitianDiagonal : Continuous (@hermitianDiagonal N) := by
  apply Continuous.subtype_mk
  exact (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).matrix_diagonal

private theorem isProperMap_of_compact_parameterization
    {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    [T2Space F] [CompactlyCoherentSpace F] [CompactSpace G]
    {f : E → F} (hf : Continuous f) {g : G × F → E} (hg : Continuous g)
    (hparam : ∀ x, ∃ u, g (u, f x) = x) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK => ?_⟩
  have hImage := (isCompact_univ.prod hK : IsCompact ((univ : Set G) ×ˢ K)).image hg
  refine hImage.of_isClosed_subset (hK.isClosed.preimage hf) ?_
  intro x hx
  obtain ⟨u, hu⟩ := hparam x
  exact ⟨(u, f x), ⟨mem_univ _, hx⟩, hu⟩

/-- The inverse image of a compact set of eigenvalue rows is compact.
Each matrix over such a row is a unitary conjugate of its diagonal. -/
theorem isProperMap_orderedHermitianEigenvalues :
    IsProperMap (@orderedHermitianEigenvalues N) := by
  refine @isProperMap_of_compact_parameterization (Hermitian N) (Fin N → ℝ)
    (OV.MatrixModel.UnitaryMatrix N) _ _ _ _ _ (OV.MatrixModel.unitary_compactSpace N)
    orderedHermitianEigenvalues continuous_orderedHermitianEigenvalues
    (fun p => hermitianConjugate p.1 (hermitianDiagonal p.2)) ?_ ?_
  · apply Continuous.subtype_mk
    let G := OV.MatrixModel.UnitaryMatrix N
    have hU : Continuous (fun p : G × (Fin N → ℝ) => (p.1 : ComplexMatrix N)) :=
      continuous_subtype_val.comp continuous_fst
    have hD : Continuous (fun p : G × (Fin N → ℝ) =>
        Matrix.diagonal fun i => (p.2 i : ℂ)) :=
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).matrix_diagonal.comp
        continuous_snd
    exact (hU.matrix_mul hD).matrix_mul hU.star
  · intro H
    obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
    refine ⟨star U, ?_⟩
    let e := hermitianConjugationContinuousEquiv U
    exact (congrArg e.symm hU).symm.trans (e.symm_apply_apply H)

/-- The real diagonal matrix is positive semidefinite exactly when all
its entries are nonnegative. -/
theorem posSemidef_hermitianDiagonal_iff (x : Fin N → ℝ) :
    (hermitianDiagonal x : ComplexMatrix N).PosSemidef ↔ ∀ i, 0 ≤ x i := by
  change (Matrix.diagonal (fun i => (x i : ℂ))).PosSemidef ↔ _
  simp

/-- The nonnegative Hermitian cone corresponds to the nonnegative
ordered chamber under the actual spectral map. -/
theorem posSemidef_iff_orderedHermitianEigenvalues_nonneg (H : Hermitian N) :
    (H : ComplexMatrix N).PosSemidef ↔ ∀ i, 0 ≤ orderedHermitianEigenvalues H i := by
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  calc
    _ ↔ (hermitianConjugate U H : ComplexMatrix N).PosSemidef := by
      have hUnit : IsUnit (U : ComplexMatrix N) := ⟨Unitary.toUnits U, rfl⟩
      rw [hermitianConjugate_coe, hUnit.posSemidef_star_right_conjugate_iff]
    _ ↔ _ := by rw [hU, posSemidef_hermitianDiagonal_iff]

/-- Positive definiteness corresponds exactly to positivity of every
ordered eigenvalue, with multiplicity retained. -/
theorem posDef_iff_orderedHermitianEigenvalues_pos (H : Hermitian N) :
    (H : ComplexMatrix N).PosDef ↔ ∀ i, 0 < orderedHermitianEigenvalues H i := by
  obtain ⟨U,hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  calc
    _ ↔ (hermitianConjugate U H : ComplexMatrix N).PosDef := by
      have hUnit : IsUnit (U : ComplexMatrix N) := ⟨Unitary.toUnits U, rfl⟩
      rw [hermitianConjugate_coe, hUnit.posDef_star_right_conjugate_iff]
    _ ↔ _ := by
      rw [hU]
      change (Matrix.diagonal (fun i => (orderedHermitianEigenvalues H i : ℂ))).PosDef ↔ _
      rw [Matrix.posDef_diagonal_iff]
      simp

/-- The closed cone of nonnegative Hermitian matrices in Proposition 3.5. -/
abbrev PositiveHermitian (N : ℕ) := ↥{ H : Hermitian N | (H : ComplexMatrix N).PosSemidef }

theorem isClosed_positiveHermitian :
    IsClosed { H : Hermitian N | (H : ComplexMatrix N).PosSemidef } := by
  have hset :
      { H : Hermitian N | (H : ComplexMatrix N).PosSemidef } =
        ⋂ i, { H : Hermitian N | 0 ≤ orderedHermitianEigenvalues H i } := by
    ext H
    simpa only [mem_ofPred_eq, mem_iInter] using
      posSemidef_iff_orderedHermitianEigenvalues_nonneg H
  rw [hset]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_apply i).comp continuous_orderedHermitianEigenvalues)

noncomputable def positiveHermitianEigenvalues (H : PositiveHermitian N) : WFin N :=
  ⟨orderedHermitianEigenvalues H.val, antitone_orderedHermitianEigenvalues H.val,
    (posSemidef_iff_orderedHermitianEigenvalues_nonneg H.val).mp H.property⟩

def positiveHermitianDiagonal (x : WFin N) : PositiveHermitian N :=
  ⟨hermitianDiagonal x.val, (posSemidef_hermitianDiagonal_iff x.val).mpr x.property.2⟩

theorem continuous_positiveHermitianEigenvalues : Continuous (@positiveHermitianEigenvalues N) :=
  (continuous_orderedHermitianEigenvalues.comp continuous_subtype_val).subtype_mk _

theorem continuous_positiveHermitianDiagonal : Continuous (@positiveHermitianDiagonal N) :=
  (continuous_hermitianDiagonal.comp continuous_subtype_val).subtype_mk _

@[simp] theorem positiveHermitianEigenvalues_diagonal (x : WFin N) :
    positiveHermitianEigenvalues (positiveHermitianDiagonal x) = x :=
  Subtype.ext (orderedHermitianEigenvalues_diagonal x.val x.property.1)

/-- The positive-cone spectral map is proper for the product subspace
topology of the closed ordered chamber. -/
theorem isProperMap_positiveHermitianEigenvalues : IsProperMap (@positiveHermitianEigenvalues N) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_positiveHermitianEigenvalues, ?_⟩
  intro K hK
  have hK' := hK.image (continuous_subtype_val : Continuous (Subtype.val : WFin N → Fin N → ℝ))
  have hm := isProperMap_orderedHermitianEigenvalues.isCompact_preimage hK'
  have h := isClosed_positiveHermitian.isClosedEmbedding_subtypeVal.isCompact_preimage hm
  convert h using 1
  ext H
  change positiveHermitianEigenvalues H ∈ K ↔
    (positiveHermitianEigenvalues H).val ∈ Subtype.val '' K
  exact ⟨fun hx => mem_image_of_mem _ hx,
    fun ⟨x, hx, he⟩ => Subtype.val_injective he ▸ hx⟩

/-- In Proposition 3.5, pulling back a chamber test by ordered
eigenvalues preserves continuity and vanishing at infinity. -/
noncomputable def spectralC0Pullback (f : C₀(WFin N, ℝ)) : C₀(PositiveHermitian N, ℝ) :=
  f.comp ⟨⟨positiveHermitianEigenvalues, continuous_positiveHermitianEigenvalues⟩,
    (isProperMap_iff_tendsto_cocompact.mp isProperMap_positiveHermitianEigenvalues).2⟩

@[simp] theorem spectralC0Pullback_apply (f : C₀(WFin N, ℝ)) (H : PositiveHermitian N) :
    spectralC0Pullback f H = f (positiveHermitianEigenvalues H) := rfl


/-- The diagonal section is proper since it is a continuous right inverse
of the spectral map. -/
theorem isProperMap_positiveHermitianDiagonal : IsProperMap (@positiveHermitianDiagonal N) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_positiveHermitianDiagonal, ?_⟩
  intro K hK
  refine (hK.image continuous_positiveHermitianEigenvalues).of_isClosed_subset
    (hK.isClosed.preimage continuous_positiveHermitianDiagonal) ?_
  intro x hx
  exact ⟨positiveHermitianDiagonal x, hx, positiveHermitianEigenvalues_diagonal x⟩

/-- Proposition 3.5's transfer of the Feller property, given the matrix
Feller semigroup and the spectral transition identity at the diagonal start. -/
theorem isFeller_of_positiveHermitianEigenvalues (Q : MarkovSemigroup (PositiveHermitian N))
    (P : MarkovSemigroup (WFin N)) (hQ : IsFeller Q)
    (hspectral : ∀ t x, (Q.kernel t (positiveHermitianDiagonal x)).map positiveHermitianEigenvalues =
      P.kernel t x) : IsFeller P := by
  have hIntegral (f : C₀(WFin N, ℝ)) (t : Time) (x : WFin N) :
      (∫ y, f y ∂P.kernel t x) =
        ∫ H, spectralC0Pullback f H ∂Q.kernel t (positiveHermitianDiagonal x) := by
    rw [← hspectral t x]
    exact integral_map continuous_positiveHermitianEigenvalues.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  constructor
  · intro t f
    obtain ⟨g, hg⟩ := hQ.1 t (spectralC0Pullback f)
    let e : CocompactMap (WFin N) (PositiveHermitian N) :=
      ⟨⟨positiveHermitianDiagonal, continuous_positiveHermitianDiagonal⟩,
        (isProperMap_iff_tendsto_cocompact.mp isProperMap_positiveHermitianDiagonal).2⟩
    refine ⟨g.comp e, fun x => ?_⟩
    change g (positiveHermitianDiagonal x) = _
    rw [hg, hIntegral]
  · intro f x
    have ht := hQ.2 (spectralC0Pullback f) (positiveHermitianDiagonal x)
    simp only [spectralC0Pullback_apply, positiveHermitianEigenvalues_diagonal] at ht
    exact ht.congr' (Eventually.of_forall fun t => (hIntegral f t x).symm)

end ISDE.Finite
