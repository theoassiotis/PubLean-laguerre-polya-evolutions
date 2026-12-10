import ISDE.Finite.FiniteMatrixEigenvalueSemigroup
import ISDE.Finite.MatrixAffineOrbitSymmetry
import ISDE.Finite.MatrixInvariantTests

/-! The smooth symmetric row orbit of the actual finite semigroup and
the weighted first-derivative estimate needed for its graph-norm cutoff. -/

open Filter Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianDiagonal)
open LaguerreGeneral.Internal (vectorPartial)

variable {N : ℕ}

/-- Extend the finite chamber orbit to all rows by evaluating the affine
matrix orbit at the real diagonal. -/
noncomputable def matrixCanonicalDiagonalOrbit (η : ℝ) (t : ℝ≥0) (f : Hermitian N → ℝ) :
    (Fin N → ℝ) → ℝ := matrixCanonicalAffineAmbientOrbit η t f ∘ hermitianDiagonalCLM N

theorem contDiff_two_matrixCanonicalDiagonalOrbit (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (matrixCanonicalDiagonalOrbit η t f) :=
  (contDiff_two_matrixCanonicalAffineAmbientOrbit η t f hf hc).comp (hermitianDiagonalCLM N).contDiff

theorem matrixCanonicalDiagonalOrbit_symmetric (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Measurable f)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) H, f (hermitianConjugate U H) = f H)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    matrixCanonicalDiagonalOrbit η t f (x ∘ σ) = matrixCanonicalDiagonalOrbit η t f x :=
  matrixCanonicalAffineAmbientOrbit_diagonal_symmetric η t f hf hinv σ x

/-- On the chamber, the ambient diagonal orbit agrees with the canonical
Feller semigroup applied to the initial invariant test. -/
theorem matrixCanonicalDiagonalOrbit_eq_operator (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) H, f (hermitianConjugate U H) = f H)
    (x : WFin N) : matrixCanonicalDiagonalOrbit η t f x.val =
      (isFeller_finiteMatrixEigenvalueSemigroup η N).operator t (invariantDiagonalTestC0 f hf hc) x := by
  let H := positiveHermitianDiagonal x
  let Q := matrixMarkovSemigroup η N
  let v := invariantDiagonalTestC0 f hf hc
  change matrixCanonicalAffineAmbientOrbit η t f H.val = _
  rw [matrixCanonicalAffineAmbientOrbit_eq_operator η t f hf hc H, IsFeller.operator_apply,
    IsFeller.operator_apply]
  change (∫ Y, matrixAmbientTestRestrictionC0 f hf hc Y ∂Q.kernel t H) =
    ∫ y, v y ∂spectralMatrixKernel (Q.kernel t) x
  have hv : Measurable (fun y => v y) := v.continuous.measurable
  rw [spectralMatrixKernel_apply, integral_map continuous_positiveHermitianEigenvalues.measurable.aemeasurable
    hv.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with Y
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal Y.val
  change f Y.val = f (hermitianDiagonal (orderedHermitianEigenvalues Y.val))
  rw [← hU, hinv]

/-- One positive-cone C₀ orbit controls every weighted row partial
derivative, including coordinates at zero or at ties. -/
theorem norm_weighted_vectorPartial_matrixCanonicalDiagonalOrbit_le (η : ℝ) (t : ℝ≥0)
    (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (x : WFin N) (i : Fin N) :
    ‖x.val i * vectorPartial (matrixCanonicalDiagonalOrbit η t f) i x.val‖ ≤
      (isFeller_matrixMarkovSemigroup η N).operator t (matrixAffineDerivativeEnvelopeC0 f hf hc)
        (positiveHermitianDiagonal x) := by
  let H := positiveHermitianDiagonal x
  let D := hermitianDiagonalCLM N
  let v : Fin N → ℝ := x.val i • Pi.single i 1
  let u := matrixCanonicalAffineAmbientOrbit η t f
  have hv (j : Fin N) : v j = if j = i then x.val i else 0 := by
    simp [v, Pi.single_apply, eq_comm, mul_ite]
  have hV : (D v : ComplexMatrix N).PosSemidef := by
    apply (posSemidef_hermitianDiagonal_iff v).mpr
    intro j
    rw [hv]
    split_ifs
    · exact x.property.2 i
    · exact le_rfl
  have hHV : ((H.val - D v : Hermitian N) : ComplexMatrix N).PosSemidef := by
    change ((D x.val - D v : Hermitian N) : ComplexMatrix N).PosSemidef
    rw [← D.map_sub]
    apply (posSemidef_hermitianDiagonal_iff (x.val - v)).mpr
    intro j
    change 0 ≤ x.val j - v j
    rw [hv]
    split_ifs with hji
    · rw [hji, sub_self]
    · simpa only [sub_zero] using x.property.2 j
  have hu := contDiff_two_matrixCanonicalAffineAmbientOrbit η t f hf hc
  have hd := (((hu.differentiable (by norm_num) (D x.val)).hasFDerivAt).comp x.val D.hasFDerivAt).fderiv
  have he : x.val i * vectorPartial (matrixCanonicalDiagonalOrbit η t f) i x.val =
      fderiv ℝ u H.val (D v) := by
    change x.val i * fderiv ℝ (u ∘ D) x.val (Pi.single i 1) = fderiv ℝ u (D x.val) (D v)
    rw [hd, ContinuousLinearMap.comp_apply]
    simp only [u, v, map_smul, smul_eq_mul]
  rw [he]
  exact norm_fderiv_matrixCanonicalAffineAmbientOrbit_apply_le η t
    (integrable_matrixCanonicalAffineLaw_norm_pow η N t 0) f hf hc H (D v) hV hHV

theorem tendsto_weighted_vectorPartial_matrixCanonicalDiagonalOrbit_cocompact
    (η : ℝ) (t : ℝ≥0) (f : Hermitian N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (i : Fin N) : Tendsto
      (fun x : WFin N => x.val i * vectorPartial (matrixCanonicalDiagonalOrbit η t f) i x.val)
      (cocompact (WFin N)) (𝓝 0) :=
  squeeze_zero_norm (fun x => norm_weighted_vectorPartial_matrixCanonicalDiagonalOrbit_le η t f hf hc x i)
    ((zero_at_infty
      ((isFeller_matrixMarkovSemigroup η N).operator t (matrixAffineDerivativeEnvelopeC0 f hf hc))).comp
      (isProperMap_iff_tendsto_cocompact.mp isProperMap_positiveHermitianDiagonal).2)

end ISDE.Finite
