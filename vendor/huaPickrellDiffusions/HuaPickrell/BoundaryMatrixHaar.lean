module

public import HuaPickrell.BoundaryMatrixCompression
public import HuaPickrell.BoundaryMatrixGaussian
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic

/-! # The beta-two Dirichlet law of a Haar unitary row

The sphere, Gaussian and weight computations follow `OV.UnitaryRows`,
`OV.UnitaryGaussian`, `OV.SphereOrbit`, `OV.HaarGaussianWeights`,
`OV.GaussianGammaReduction` and `OV.GaussianCoordinates` in the bundled `OV` modules. The weights
land directly in Orbital Beta's native measure on real-valued vectors.

-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set TopologicalSpace
open scoped ComplexInnerProductSpace ENNReal

namespace HuaPickrell.BoundaryMatrix

open OrbitalBeta.Draft

instance unitaryHaar_invInvariant (N : ℕ) : Measure.IsInvInvariant (unitaryHaar N) := by
  constructor
  have : IsProbabilityMeasure (unitaryHaar N).inv := by
    change IsProbabilityMeasure ((unitaryHaar N).map Inv.inv)
    infer_instance
  have he := Measure.haarMeasure_unique (unitaryHaar N).inv
    (⊤ : PositiveCompacts (UnitaryMatrix N))
  simp only [PositiveCompacts.coe_top, measure_univ, one_smul] at he
  change (unitaryHaar N).inv = Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix N))
  exact he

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

noncomputable def squaredCoordinates {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ :=
  fun i => ‖v i‖ ^ 2

theorem measurable_squaredCoordinates (N : ℕ) : Measurable (@squaredCoordinates N) :=
  Measurable.of_eval (fun i => ((PiLp.continuous_apply 2 _ i).norm.pow 2).measurable)

/-- Inversion swaps a unitary row and column, up to conjugation. Squared
moduli remove that conjugation. -/
theorem haar_row_sq_eq_column_sq (N : ℕ) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (rowWeights i) =
      (unitaryHaar (N + 1)).map (fun U => squaredCoordinates (unitaryColumn i U)) := by
  have hm : Measurable (fun U : UnitaryMatrix (N + 1) => squaredCoordinates (unitaryColumn i U)) :=
    (measurable_squaredCoordinates _).comp (continuous_unitaryColumn i).measurable
  have he : (rowWeights i : UnitaryMatrix (N + 1) → Fin (N + 1) → ℝ) =
      (fun U => squaredCoordinates (unitaryColumn i U)) ∘ Inv.inv := by
    funext U j
    change ‖(U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ ^ 2 =
      ‖((U⁻¹ : UnitaryMatrix (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i‖ ^ 2
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_apply, norm_star]
  rw [he, ← Measure.map_map hm measurable_inv, Measure.map_inv_eq_self]

theorem haar_row_sq_eq_normalizedGaussian (N : ℕ) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (rowWeights i) =
      (normalizedGaussian (N + 1)).map squaredCoordinates := by
  rw [haar_row_sq_eq_column_sq, normalizedGaussian_eq_haar_column N i,
    Measure.map_map (measurable_squaredCoordinates _) (continuous_unitaryColumn i).measurable]
  rfl

noncomputable def halfSquaredCoordinates {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ :=
  fun i => ‖v i‖ ^ 2 / 2

theorem measurable_halfSquaredCoordinates (N : ℕ) : Measurable (@halfSquaredCoordinates N) :=
  Measurable.of_eval (fun i => (((PiLp.continuous_apply 2 _ i).norm.pow 2).div_const 2).measurable)

theorem squared_normalizedVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    squaredCoordinates (normalizedVector v) i = ‖v i‖ ^ 2 / ‖v‖ ^ 2 := by
  simp only [squaredCoordinates, normalizedVector, PiLp.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow, div_eq_mul_inv]
  ring

theorem map_pi_sigmaUncurry {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (μ : (i : I) → J i → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi (fun i => Measure.pi (μ i))).map
      (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) =
        Measure.pi (fun p : (i : I) × J i => μ p.1 p.2) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, mem_univ_pi, Sigma.forall]
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

theorem stdGaussian_complex_pi_finite (ι : Type*) [Fintype ι] :
    (Measure.pi (fun _ : ι => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (ι)) := by
  classical
  let B := fun _ : ι => Complex.orthonormalBasisOneI
  let b := Pi.orthonormalBasis B
  let μ := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  let f : (Fin 2 → ℝ) → ℂ := fun x => ∑ j, x j • Complex.orthonormalBasisOneI j
  have hf : Measurable f := by fun_prop
  have hscalar : μ.map f = stdGaussian ℂ :=
    (stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm
  have hp := Measure.pi_map_pi (μ := fun _ : ι => μ) (f := fun _ => f)
    (fun _ : ι => hf.aemeasurable)
  change (Measure.pi (fun _ : ι => μ)).map (fun x i => f (x i)) =
    Measure.pi (fun _ : ι => μ.map f) at hp
  rw [hscalar] at hp
  have hmf : Measurable (fun x : ι → Fin 2 → ℝ => fun i => f (x i)) :=
    Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hmu : Measurable (fun (x : ι → Fin 2 → ℝ) (p : (i : ι) × Fin 2) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [← hp, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hmf,
    stdGaussian_eq_map_pi_orthonormalBasis b,
    ← map_pi_sigmaUncurry (fun (_ : ι) (_ : Fin 2) => gaussianReal 0 1),
    Measure.map_map (by fun_prop) hmu]
  congr 1
  funext x
  apply (WithLp.equiv 2 (ι → ℂ)).injective
  funext i
  change f (x i) = (∑ p : (j : ι) × Fin 2, x p.1 p.2 • b p) i
  simp [b, B, Pi.orthonormalBasis_apply, Pi.single_apply, Fintype.sum_sigma, f,
    Finset.sum_add_distrib]

theorem stdGaussian_complex_pi (N : ℕ) :
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) := stdGaussian_complex_pi_finite (Fin N)

private theorem halfSquaredCoordinates_gamma (N : ℕ) :
    (stdGaussian (EuclideanSpace ℂ (Fin N))).map halfSquaredCoordinates =
      Measure.pi (fun _ : Fin N => gammaMeasure 1 1) := by
  rw [← stdGaussian_complex_pi N,
    Measure.map_map (measurable_halfSquaredCoordinates _) (PiLp.continuous_toLp 2 _).measurable]
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) :=
    (continuous_norm.pow 2 |>.div_const 2).measurable
  have he := Measure.pi_map_pi (μ := fun _ : Fin N => stdGaussian ℂ)
    (f := fun _ (z : ℂ) => ‖z‖ ^ 2 / 2) (fun _ => hm.aemeasurable)
  rw [stdGaussian_complex_halfSquared_gamma] at he
  exact he

private theorem squared_normalizedVector_eq_gammaNormalization {N : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) :
    squaredCoordinates (normalizedVector v) =
      (fun i => halfSquaredCoordinates v i / ∑ j, halfSquaredCoordinates v j) := by
  funext i
  rw [squared_normalizedVector]
  change ‖v i‖ ^ 2 / ‖v‖ ^ 2 = (‖v i‖ ^ 2 / 2) / (∑ j, ‖v j‖ ^ 2 / 2)
  rw [← sum_div, ← EuclideanSpace.norm_sq_eq]
  simp [div_div_div_cancel_right₀]

/-- The squared moduli of any row of a Haar unitary have the native symmetric
Dirichlet law at beta two. Real and imaginary Gaussian variances are one. -/
theorem haarRowDirichlet (N : ℕ) (i : Fin (N + 1)) (t : PositiveTheta)
    (ht : t.val = 1) :
    (unitaryHaar (N + 1)).map (rowWeights i) = dirichletWeights (N + 1) t := by
  have hm : Measurable (fun g : Fin (N + 1) → ℝ => fun j => g j / ∑ k, g k) := by
    fun_prop
  rw [haar_row_sq_eq_normalizedGaussian, normalizedGaussian, dirichletWeights,
    Measure.map_map (measurable_squaredCoordinates _) (measurable_normalizedVector _), ht,
    ← halfSquaredCoordinates_gamma (N + 1),
    Measure.map_map hm (measurable_halfSquaredCoordinates _)]
  congr 1
  exact funext squared_normalizedVector_eq_gammaNormalization

end HuaPickrell.BoundaryMatrix
