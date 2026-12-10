import ISDE.Intertwiners.HaarCompressionAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The normalized isotropic complex Gaussian law and the unitary Haar column and row.

The normalized Gaussian and Haar constructions follow the bundled `OV` interfaces. 
-/

/-! Source module `OV.UnitaryRows`. -/


open Matrix MeasureTheory Set Module WithLp

namespace OV.MatrixModel

theorem exists_unitary_column {N : ℕ} (v : EuclideanSpace ℂ (Fin (N + 1)))
    (hv : ‖v‖ = 1) (i : Fin (N + 1)) :
    ∃ U : UnitaryMatrix (N + 1), ∀ j, (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i = v j := by
  classical
  have ho : Orthonormal ℂ (({i} : Set (Fin (N + 1))).domRestrict
      (fun _ : Fin (N + 1) => v)) := by
    apply orthonormal_subsingleton_iff.mpr
    intro _
    exact hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun (Fin (N + 1)) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin (N + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  intro j
  change (EuclideanSpace.basisFun (Fin (N + 1)) ℂ).toBasis.toMatrix b j i = v j
  rw [Basis.toMatrix_apply, hb i (mem_singleton i)]
  rfl

end OV.MatrixModel


/-! Source module `OV.UnitaryGaussian`. -/


open Matrix MeasureTheory ProbabilityTheory Module WithLp
open scoped ComplexInnerProductSpace

namespace OV.MatrixModel

theorem norm_unitary_mulVec {N : ℕ} (U : UnitaryMatrix N) (v : EuclideanSpace ℂ (Fin N)) :
    ‖(toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ = ‖v‖ := by
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hi : inner ℂ (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))
      (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N)) = inner ℂ v v := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change (star (ofLp v) ᵥ* (star (U : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ))) ⬝ᵥ ofLp v = _
    rw [hU, Matrix.vecMul_one, dotProduct_comm]
    rfl
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hs : ‖(toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ ^ 2 =
      ‖v‖ ^ 2 := by exact_mod_cast hi
  nlinarith [norm_nonneg v,
    norm_nonneg (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))]

/-- Multiplication by a unitary matrix as a complex linear isometric equivalence. -/
noncomputable def unitaryVectorEquiv {N : ℕ} (U : UnitaryMatrix N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm)
  norm_map' := norm_unitary_mulVec U

theorem unitaryVectorEquiv_apply {N : ℕ} (U : UnitaryMatrix N) (v : EuclideanSpace ℂ (Fin N)) :
    unitaryVectorEquiv U v = toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) := rfl

noncomputable def unitaryVectorRealEquiv {N : ℕ} (U : UnitaryMatrix N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := (unitaryVectorEquiv U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (unitaryVectorEquiv U).norm_map

/-- Standard real-isotropic Gaussian vectors in complex Euclidean space are
invariant under complex unitary transformations. -/
theorem stdGaussian_unitary_invariant {N : ℕ} (U : UnitaryMatrix N) :
    (stdGaussian (EuclideanSpace ℂ (Fin N))).map (unitaryVectorEquiv U) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) :=
  stdGaussian_map (unitaryVectorRealEquiv U)

noncomputable def normalizedVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) := ‖v‖⁻¹ • v

theorem measurable_normalizedVector (N : ℕ) : Measurable (@normalizedVector N) :=
  measurable_norm.inv.smul measurable_id

theorem normalizedVector_unitary {N : ℕ} (U : UnitaryMatrix N)
    (v : EuclideanSpace ℂ (Fin N)) :
    normalizedVector (unitaryVectorEquiv U v) = unitaryVectorEquiv U (normalizedVector v) := by
  change ‖unitaryVectorRealEquiv U v‖⁻¹ • unitaryVectorRealEquiv U v =
    unitaryVectorRealEquiv U (‖v‖⁻¹ • v)
  rw [(unitaryVectorRealEquiv U).norm_map, map_smul]

theorem normalizedVector_norm {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    ‖normalizedVector v‖ = 1 := by
  rw [normalizedVector, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

noncomputable def normalizedGaussian (N : ℕ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N))).map normalizedVector

instance normalizedGaussian_probability (N : ℕ) : IsProbabilityMeasure (normalizedGaussian N) := by
  unfold normalizedGaussian
  infer_instance

theorem normalizedGaussian_unitary_invariant {N : ℕ} (U : UnitaryMatrix N) :
    (normalizedGaussian N).map (unitaryVectorEquiv U) = normalizedGaussian N := by
  rw [normalizedGaussian, Measure.map_map (unitaryVectorEquiv U).continuous.measurable
    (measurable_normalizedVector N)]
  have he : (unitaryVectorEquiv U) ∘ normalizedVector = normalizedVector ∘ (unitaryVectorEquiv U) := by
    funext v
    exact (normalizedVector_unitary U v).symm
  rw [he, ← Measure.map_map (measurable_normalizedVector N)
    (unitaryVectorEquiv U).continuous.measurable, stdGaussian_unitary_invariant]

/-- A nondegenerate finite-dimensional standard Gaussian avoids the origin. -/
theorem stdGaussian_ae_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∀ᵐ v ∂stdGaussian E, v ≠ 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  let i : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hz : ∀ᵐ t ∂gaussianReal 0 1, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hcoord := (measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1) i).quasiMeasurePreserving.ae hz
  rw [stdGaussian]
  apply (ae_map_iff (by fun_prop : Measurable
    (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ j, x j • b j)).aemeasurable
      (measurableSet_singleton (0 : E)).compl).mpr
  filter_upwards [hcoord] with x hx
  intro he
  have hb : (∑ j, x j • b j) = b.repr.symm (toLp 2 x) := b.sum_repr_symm _
  rw [hb] at he
  have hz' : toLp 2 x = (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    b.repr.symm.injective (by simpa using he)
  exact hx (congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => v i) hz')

theorem normalizedGaussian_ae_norm_one (N : ℕ) :
    ∀ᵐ v ∂normalizedGaussian (N + 1), ‖v‖ = 1 := by
  rw [normalizedGaussian]
  apply (ae_map_iff (measurable_normalizedVector (N + 1)).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  filter_upwards [stdGaussian_ae_ne_zero (EuclideanSpace ℂ (Fin (N + 1)))] with v hv
  exact normalizedVector_norm hv

end OV.MatrixModel


/-! Source module `OV.SphereOrbit`. -/


open Matrix MeasureTheory Set WithLp

namespace OV.MatrixModel

def unitaryColumn {N : ℕ} (i : Fin N) (U : UnitaryMatrix N) : EuclideanSpace ℂ (Fin N) :=
  toLp 2 (fun j => (U : Matrix (Fin N) (Fin N) ℂ) j i)

theorem continuous_unitaryColumn {N : ℕ} (i : Fin N) : Continuous (unitaryColumn i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun j =>
    (continuous_subtype_val : Continuous
      (Subtype.val : UnitaryMatrix N → Matrix (Fin N) (Fin N) ℂ)).matrix_elem j i))

theorem unitaryColumn_mul {N : ℕ} (i : Fin N) (U V : UnitaryMatrix N) :
    unitaryColumn i (U * V) = unitaryVectorEquiv U (unitaryColumn i V) := by
  rw [unitaryVectorEquiv_apply]
  apply (WithLp.equiv 2 (Fin N → ℂ)).injective
  funext j
  change ((U * V : UnitaryMatrix N) : Matrix (Fin N) (Fin N) ℂ) j i =
    ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ fun k => (V : Matrix (Fin N) (Fin N) ℂ) k i) j
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem continuous_unitaryVectorAction (N : ℕ) :
    Continuous (fun p : UnitaryMatrix N × EuclideanSpace ℂ (Fin N) => unitaryVectorEquiv p.1 p.2) := by
  change Continuous (fun p : UnitaryMatrix N × EuclideanSpace ℂ (Fin N) =>
    toLp 2 ((p.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ p.2))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  change Continuous (fun p : UnitaryMatrix N × EuclideanSpace ℂ (Fin N) =>
    ∑ j, (p.1 : Matrix (Fin N) (Fin N) ℂ) i j * p.2 j)
  apply continuous_finsetSum
  intro j _
  exact (((continuous_subtype_val : Continuous
    (Subtype.val : UnitaryMatrix N → Matrix (Fin N) (Fin N) ℂ)).matrix_elem i j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

theorem haar_vector_orbit_eq_column {N : ℕ} (v : EuclideanSpace ℂ (Fin (N + 1)))
    (hv : ‖v‖ = 1) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (fun U => unitaryVectorEquiv U v) =
      (unitaryHaar (N + 1)).map (unitaryColumn i) := by
  obtain ⟨V, hV⟩ := exists_unitary_column v hv i
  have heV : unitaryColumn i V = v := by
    apply (WithLp.equiv 2 (Fin (N + 1) → ℂ)).injective
    exact funext hV
  have he : (fun U : UnitaryMatrix (N + 1) => unitaryVectorEquiv U v) =
      unitaryColumn i ∘ (fun U => U * V) := by
    funext U
    rw [Function.comp_apply, unitaryColumn_mul, heV]
  rw [he, ← Measure.map_map (continuous_unitaryColumn i).measurable (measurable_mul_const V),
    map_mul_right_eq_self]

/-- Haar columns are the unique unitary-invariant probability law supported on
the unit sphere. The support hypothesis excludes the possible atom at zero. -/
theorem sphere_invariant_eq_column (N : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin (N + 1)))) [IsProbabilityMeasure μ]
    (hi : ∀ U : UnitaryMatrix (N + 1), μ.map (unitaryVectorEquiv U) = μ)
    (hsphere : ∀ᵐ v ∂μ, ‖v‖ = 1) (i : Fin (N + 1)) :
    μ = (unitaryHaar (N + 1)).map (unitaryColumn i) := by
  ext s hs
  have hm : Measurable (fun p : EuclideanSpace ℂ (Fin (N + 1)) × UnitaryMatrix (N + 1) =>
      unitaryVectorEquiv p.2 p.1) :=
    ((continuous_unitaryVectorAction (N + 1)).comp continuous_swap).measurable
  have hpre := hm hs
  calc
    _ = ∫⁻ _ : UnitaryMatrix (N + 1), μ s ∂unitaryHaar (N + 1) := by simp
    _ = ∫⁻ U, μ ((unitaryVectorEquiv U) ⁻¹' s) ∂unitaryHaar (N + 1) := by
      apply lintegral_congr
      intro U
      rw [← Measure.map_apply (unitaryVectorEquiv U).continuous.measurable hs, hi U]
    _ = (μ.prod (unitaryHaar (N + 1)))
        ((fun p => unitaryVectorEquiv p.2 p.1) ⁻¹' s) := (Measure.prod_apply_symm hpre).symm
    _ = ∫⁻ v, (unitaryHaar (N + 1)) ((fun U => unitaryVectorEquiv U v) ⁻¹' s) ∂μ :=
      Measure.prod_apply hpre
    _ = ∫⁻ _ : EuclideanSpace ℂ (Fin (N + 1)),
        ((unitaryHaar (N + 1)).map (unitaryColumn i)) s ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hsphere] with v hv
      have hmv : Measurable (fun U : UnitaryMatrix (N + 1) => unitaryVectorEquiv U v) :=
        ((continuous_unitaryVectorAction (N + 1)).comp
          (continuous_id.prodMk continuous_const)).measurable
      rw [← Measure.map_apply hmv hs, haar_vector_orbit_eq_column v hv i]
    _ = _ := by simp

/-- A Haar column has exactly the normalized complex Gaussian vector law. -/
theorem normalizedGaussian_eq_haar_column (N : ℕ) (i : Fin (N + 1)) :
    normalizedGaussian (N + 1) = (unitaryHaar (N + 1)).map (unitaryColumn i) :=
  sphere_invariant_eq_column N _ normalizedGaussian_unitary_invariant
    (normalizedGaussian_ae_norm_one N) i

end OV.MatrixModel


/-! Source module `OV.HaarGaussianWeights`. -/


open Matrix MeasureTheory Set WithLp

namespace OV.MatrixModel

noncomputable def squaredCoordinates {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ :=
  fun i => ‖v i‖ ^ 2

theorem measurable_squaredCoordinates (N : ℕ) : Measurable (@squaredCoordinates N) :=
  Measurable.of_eval (fun i => ((PiLp.continuous_apply 2 _ i).norm.pow 2).measurable)

/-- Inversion swaps a unitary row and column, up to conjugation. Squared
moduli remove that conjugation. -/
theorem haar_row_sq_eq_column_sq (N : ℕ) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (fun U => (rowWeights U i).val) =
      (unitaryHaar (N + 1)).map (fun U => squaredCoordinates (unitaryColumn i U)) := by
  have hm : Measurable (fun U : UnitaryMatrix (N + 1) => squaredCoordinates (unitaryColumn i U)) :=
    (measurable_squaredCoordinates _).comp (continuous_unitaryColumn i).measurable
  have he : (fun U : UnitaryMatrix (N + 1) => (rowWeights U i).val) =
      (fun U => squaredCoordinates (unitaryColumn i U)) ∘ Inv.inv := by
    funext U j
    change ‖(U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ ^ 2 =
      ‖((U⁻¹ : UnitaryMatrix (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i‖ ^ 2
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_apply, norm_star]
  rw [he, ← Measure.map_map hm measurable_inv, Measure.map_inv_eq_self]

theorem haar_row_sq_eq_normalizedGaussian (N : ℕ) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (fun U => (rowWeights U i).val) =
      (normalizedGaussian (N + 1)).map squaredCoordinates := by
  rw [haar_row_sq_eq_column_sq, normalizedGaussian_eq_haar_column N i,
    Measure.map_map (measurable_squaredCoordinates _) (continuous_unitaryColumn i).measurable]
  rfl

end OV.MatrixModel
